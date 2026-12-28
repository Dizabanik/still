// SPDX-License-Identifier: Apache-2.0
// C++20 reference benchmark for Whisky vs C++20 vs Rust comparison.
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <thread>
#include <vector>

struct alignas(64) CacheLineU64 { std::atomic<uint64_t> v{0}; };

struct UnpaddedPair {
    std::atomic<uint64_t> a{0};
    std::atomic<uint64_t> b{0};
};

struct PaddedPair {
    CacheLineU64 a;
    CacheLineU64 b;
};

struct SpscRing {
    alignas(64) std::atomic<uint64_t> tail{0};
    uint64_t head_cache{0};
    alignas(64) std::atomic<uint64_t> head{0};
    uint64_t tail_cache{0};
    uint64_t mask;
    uint64_t cap;
    std::vector<uint64_t> buf;
    explicit SpscRing(uint64_t c) : mask(c - 1), cap(c), buf(c, 0) {}
    bool try_push(uint64_t x) {
        uint64_t t = tail.load(std::memory_order_relaxed);
        if (t - head_cache >= cap) {
            head_cache = head.load(std::memory_order_acquire);
            if (t - head_cache >= cap) return false;
        }
        buf[t & mask] = x;
        tail.store(t + 1, std::memory_order_release);
        return true;
    }
    bool try_pop(uint64_t &out) {
        uint64_t h = head.load(std::memory_order_relaxed);
        if (h == tail_cache) {
            tail_cache = tail.load(std::memory_order_acquire);
            if (h == tail_cache) return false;
        }
        out = buf[h & mask];
        head.store(h + 1, std::memory_order_release);
        return true;
    }
};

struct VyukovSlot {
    alignas(64) std::atomic<uint64_t> seq{0};
    uint64_t data{0};
};

struct MpscQueue {
    alignas(64) std::atomic<uint64_t> enq_pos{0};
    alignas(64) uint64_t deq_pos{0};
    uint64_t mask;
    std::vector<VyukovSlot> buf;
    explicit MpscQueue(uint64_t c) : mask(c - 1), buf(c) {
        for (uint64_t i = 0; i < c; ++i) buf[i].seq.store(i, std::memory_order_relaxed);
    }
    bool try_push(uint64_t x) {
        for (;;) {
            uint64_t pos = enq_pos.load(std::memory_order_relaxed);
            VyukovSlot &cell = buf[pos & mask];
            uint64_t seq = cell.seq.load(std::memory_order_acquire);
            uint64_t diff = seq - pos;
            if (diff == 0) {
                if (enq_pos.compare_exchange_weak(pos, pos + 1, std::memory_order_acq_rel, std::memory_order_relaxed)) {
                    cell.data = x;
                    cell.seq.store(pos + 1, std::memory_order_release);
                    return true;
                }
            } else if ((diff >> 63) != 0) {
                return false;
            }
        }
    }
    bool try_pop(uint64_t &out) {
        VyukovSlot &cell = buf[deq_pos & mask];
        uint64_t seq = cell.seq.load(std::memory_order_acquire);
        uint64_t diff = seq - (deq_pos + 1);
        if (diff == 0) {
            out = cell.data;
            cell.seq.store(deq_pos + mask + 1, std::memory_order_release);
            deq_pos += 1;
            return true;
        }
        return false;
    }
};

struct MpmcQueue {
    alignas(64) std::atomic<uint64_t> enq_pos{0};
    alignas(64) std::atomic<uint64_t> deq_pos{0};
    uint64_t mask;
    std::vector<VyukovSlot> buf;
    explicit MpmcQueue(uint64_t c) : mask(c - 1), buf(c) {
        for (uint64_t i = 0; i < c; ++i) buf[i].seq.store(i, std::memory_order_relaxed);
    }
    bool try_push(uint64_t x) {
        for (;;) {
            uint64_t pos = enq_pos.load(std::memory_order_relaxed);
            VyukovSlot &cell = buf[pos & mask];
            uint64_t seq = cell.seq.load(std::memory_order_acquire);
            uint64_t diff = seq - pos;
            if (diff == 0) {
                if (enq_pos.compare_exchange_weak(pos, pos + 1, std::memory_order_acq_rel, std::memory_order_relaxed)) {
                    cell.data = x;
                    cell.seq.store(pos + 1, std::memory_order_release);
                    return true;
                }
            } else if ((diff >> 63) != 0) {
                return false;
            }
        }
    }
    bool try_pop(uint64_t &out) {
        for (;;) {
            uint64_t pos = deq_pos.load(std::memory_order_relaxed);
            VyukovSlot &cell = buf[pos & mask];
            uint64_t seq = cell.seq.load(std::memory_order_acquire);
            uint64_t diff = seq - (pos + 1);
            if (diff == 0) {
                if (deq_pos.compare_exchange_weak(pos, pos + 1, std::memory_order_acq_rel, std::memory_order_relaxed)) {
                    out = cell.data;
                    cell.seq.store(pos + mask + 1, std::memory_order_release);
                    return true;
                }
            } else if ((diff >> 63) != 0) {
                return false;
            }
        }
    }
};

static uint64_t now_ns() {
    return (uint64_t)std::chrono::duration_cast<std::chrono::nanoseconds>(
               std::chrono::steady_clock::now().time_since_epoch()).count();
}

int main() {
    constexpr uint64_t n_cnt = 200000;
    constexpr uint64_t n_cas = 100000;
    constexpr uint64_t n_fs = 1000000;
    constexpr uint64_t n_q = 400000;
    constexpr uint64_t n_mpsc = 150000;
    constexpr uint64_t n_mpmc = 150000;

    std::atomic<uint64_t> c1{0};
    uint64_t t0 = now_ns();
    for (uint64_t i = 0; i < n_cnt; ++i) c1.fetch_add(1, std::memory_order_acq_rel);
    std::printf("atomic_counter_1t_acqrel ops=%llu ns=%llu\n", (unsigned long long)n_cnt, (unsigned long long)(now_ns() - t0));

    std::atomic<uint64_t> c4{0};
    t0 = now_ns();
    {
        std::vector<std::thread> ts;
        for (int k = 0; k < 4; ++k)
            ts.emplace_back([&]{ for (uint64_t i = 0; i < n_cnt / 4; ++i) c4.fetch_add(1, std::memory_order_acq_rel); });
        for (auto &t : ts) t.join();
    }
    std::printf("atomic_counter_4t_acqrel ops=%llu ns=%llu\n", (unsigned long long)n_cnt, (unsigned long long)(now_ns() - t0));

    std::atomic<uint64_t> c4r{0};
    t0 = now_ns();
    {
        std::vector<std::thread> ts;
        for (int k = 0; k < 4; ++k)
            ts.emplace_back([&]{ for (uint64_t i = 0; i < n_cnt / 4; ++i) c4r.fetch_add(1, std::memory_order_relaxed); });
        for (auto &t : ts) t.join();
    }
    std::printf("atomic_counter_4t_relaxed ops=%llu ns=%llu\n", (unsigned long long)n_cnt, (unsigned long long)(now_ns() - t0));

    std::atomic<uint64_t> cas_t{0};
    t0 = now_ns();
    {
        std::vector<std::thread> ts;
        for (int k = 0; k < 4; ++k)
            ts.emplace_back([&]{
                for (uint64_t i = 0; i < n_cas / 4; ++i) {
                    uint64_t cur = cas_t.load(std::memory_order_acquire);
                    while (!cas_t.compare_exchange_weak(cur, cur + 1, std::memory_order_acq_rel, std::memory_order_acquire)) {}
                }
            });
        for (auto &t : ts) t.join();
    }
    std::printf("cas_contention_4t ops=%llu ns=%llu\n", (unsigned long long)n_cas, (unsigned long long)(now_ns() - t0));

    UnpaddedPair up;
    t0 = now_ns();
    {
        std::thread w0([&]{ for (uint64_t i = 0; i < n_fs; ++i) up.a.fetch_add(1, std::memory_order_relaxed); });
        std::thread w1([&]{ for (uint64_t i = 0; i < n_fs; ++i) up.b.fetch_add(1, std::memory_order_relaxed); });
        w0.join(); w1.join();
    }
    std::printf("false_sharing_unpadded ops=%llu ns=%llu\n", (unsigned long long)(n_fs * 2), (unsigned long long)(now_ns() - t0));

    PaddedPair pp;
    t0 = now_ns();
    {
        std::thread w0([&]{ for (uint64_t i = 0; i < n_fs; ++i) pp.a.v.fetch_add(1, std::memory_order_relaxed); });
        std::thread w1([&]{ for (uint64_t i = 0; i < n_fs; ++i) pp.b.v.fetch_add(1, std::memory_order_relaxed); });
        w0.join(); w1.join();
    }
    std::printf("false_sharing_padded ops=%llu ns=%llu\n", (unsigned long long)(n_fs * 2), (unsigned long long)(now_ns() - t0));

    CacheLineU64 shards[4];
    t0 = now_ns();
    {
        std::vector<std::thread> ts;
        for (int k = 0; k < 4; ++k)
            ts.emplace_back([&, k]{ for (uint64_t i = 0; i < n_cnt / 4; ++i) shards[k].v.fetch_add(1, std::memory_order_relaxed); });
        for (auto &t : ts) t.join();
    }
    std::printf("sharded_counter_4t ops=%llu ns=%llu\n", (unsigned long long)n_cnt, (unsigned long long)(now_ns() - t0));

    SpscRing q(1024);
    t0 = now_ns();
    {
        std::thread p([&]{ for (uint64_t i = 1; i <= n_q; ++i) while (!q.try_push(i)) {} });
        std::thread c([&]{ uint64_t g = 0, v = 0; while (g < n_q) if (q.try_pop(v)) ++g; });
        p.join(); c.join();
    }
    std::printf("spsc_ring_1p1c ops=%llu ns=%llu\n", (unsigned long long)n_q, (unsigned long long)(now_ns() - t0));

    MpscQueue mq(1024);
    t0 = now_ns();
    {
        std::vector<std::thread> ps;
        for (int k = 0; k < 3; ++k)
            ps.emplace_back([&]{ for (uint64_t i = 1; i <= n_mpsc / 3; ++i) while (!mq.try_push(i)) {} });
        std::thread c([&]{ uint64_t g = 0, v = 0; while (g < n_mpsc) if (mq.try_pop(v)) ++g; });
        for (auto &t : ps) t.join();
        c.join();
    }
    std::printf("mpsc_queue_3p1c ops=%llu ns=%llu\n", (unsigned long long)n_mpsc, (unsigned long long)(now_ns() - t0));

    MpmcQueue mpq(1024);
    std::atomic<uint64_t> rem{n_mpmc};
    t0 = now_ns();
    {
        std::thread p0([&]{ for (uint64_t i = 1; i <= n_mpmc / 2; ++i) while (!mpq.try_push(i)) {} });
        std::thread p1([&]{ for (uint64_t i = 1; i <= n_mpmc / 2; ++i) while (!mpq.try_push(i)) {} });
        auto cons = [&]{
            uint64_t v = 0;
            while (rem.load(std::memory_order_acquire) != 0) {
                if (mpq.try_pop(v)) rem.fetch_sub(1, std::memory_order_acq_rel);
            }
        };
        std::thread c0(cons), c1(cons);
        p0.join(); p1.join(); c0.join(); c1.join();
    }
    std::printf("mpmc_queue_2p2c ops=%llu ns=%llu\n", (unsigned long long)n_mpmc, (unsigned long long)(now_ns() - t0));
    return 0;
}
