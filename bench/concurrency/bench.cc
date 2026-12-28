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

    // 10. atomic_flag 4T spinlock
    constexpr uint64_t n_fl = 100000;
    std::atomic_flag fl = ATOMIC_FLAG_INIT;
    std::atomic<uint64_t> fl_acc{0};
    t0 = now_ns();
    {
        std::vector<std::thread> ts;
        for (int k = 0; k < 4; ++k)
            ts.emplace_back([&]{
                for (uint64_t i = 0; i < n_fl / 4; ++i) {
                    while (fl.test_and_set(std::memory_order_acq_rel)) {}
                    uint64_t v = fl_acc.load(std::memory_order_relaxed);
                    fl_acc.store(v + 1, std::memory_order_relaxed);
                    fl.clear(std::memory_order_release);
                }
            });
        for (auto &t : ts) t.join();
    }
    std::printf("atomic_flag_4t_spin ops=%llu ns=%llu\n", (unsigned long long)n_fl, (unsigned long long)(now_ns() - t0));

    // 11. atomic_bitset 4T
    constexpr uint64_t n_bs = 200000;
    std::atomic<uint64_t> words[16]{};
    t0 = now_ns();
    {
        std::vector<std::thread> ts;
        for (uint64_t tid = 0; tid < 4; ++tid)
            ts.emplace_back([&, tid]{
                for (uint64_t i = 0; i < n_bs / 4; ++i) {
                    uint64_t bit = (tid * 131 + i * 17) & 1023;
                    uint64_t w = bit >> 6;
                    uint64_t m = 1ULL << (bit & 63);
                    if ((i & 3) == 0) words[w].fetch_or(m, std::memory_order_acq_rel);
                    else if ((i & 3) == 1) words[w].fetch_and(~m, std::memory_order_acq_rel);
                    else (void)(words[w].load(std::memory_order_acquire) & m);
                }
            });
        for (auto &t : ts) t.join();
    }
    std::printf("atomic_bitset_4t ops=%llu ns=%llu\n", (unsigned long long)n_bs, (unsigned long long)(now_ns() - t0));

    // 12. seqlock read-heavy (1W + 3R)
    struct alignas(64) SeqLock32 {
        std::atomic<uint64_t> seq{0};
        std::atomic<uint64_t> data[4]{};
        void write(uint64_t a, uint64_t b, uint64_t c, uint64_t d) {
            uint64_t s = seq.load(std::memory_order_relaxed);
            seq.store(s + 1, std::memory_order_relaxed);
            std::atomic_thread_fence(std::memory_order_release);
            data[0].store(a, std::memory_order_relaxed);
            data[1].store(b, std::memory_order_relaxed);
            data[2].store(c, std::memory_order_relaxed);
            data[3].store(d, std::memory_order_relaxed);
            seq.store(s + 2, std::memory_order_release);
        }
        uint64_t read() {
            for (;;) {
                uint64_t s1 = seq.load(std::memory_order_acquire);
                if (s1 & 1) continue;
                uint64_t a = data[0].load(std::memory_order_relaxed);
                uint64_t b = data[1].load(std::memory_order_relaxed);
                uint64_t c = data[2].load(std::memory_order_relaxed);
                uint64_t d = data[3].load(std::memory_order_relaxed);
                (void)b; (void)c;
                std::atomic_thread_fence(std::memory_order_acquire);
                if (s1 == seq.load(std::memory_order_relaxed)) return a ^ d;
            }
        }
    } sl;
    constexpr uint64_t n_sl_r = 200000;
    std::atomic<uint64_t> sl_done{0}, sl_sink{0};
    t0 = now_ns();
    {
        std::thread w([&]{
            uint64_t k = 1;
            while (sl_done.load(std::memory_order_relaxed) < 3) {
                sl.write(k, k + 1, k + 2, k + 3);
                ++k;
            }
        });
        std::vector<std::thread> rs;
        for (int k = 0; k < 3; ++k)
            rs.emplace_back([&]{
                uint64_t acc = 0;
                for (uint64_t i = 0; i < n_sl_r; ++i) acc += sl.read();
                sl_sink.fetch_add(acc, std::memory_order_relaxed);
                sl_done.fetch_add(1, std::memory_order_acq_rel);
            });
        w.join();
        for (auto &t : rs) t.join();
    }
    std::printf("seqlock_read_heavy ops=%llu ns=%llu\n", (unsigned long long)(n_sl_r * 3), (unsigned long long)(now_ns() - t0));

    // 13. atomic_stack 2P2C (generation-tagged preallocated pool Treiber stack)
    struct AtomicStack {
        alignas(64) std::atomic<uint64_t> head{(0ULL << 32) | 0xffffffffULL};
        alignas(64) std::atomic<uint64_t> free_head{0};
        std::vector<std::atomic<uint64_t>> nexts;
        std::vector<uint64_t> buf;
        explicit AtomicStack(uint64_t c) : nexts(c), buf(c, 0) {
            for (uint64_t i = 0; i < c; ++i)
                nexts[i].store(i + 1 < c ? i + 1 : 0xffffffffULL, std::memory_order_relaxed);
        }
        static uint64_t pack(uint64_t g, uint64_t i) { return (g << 32) | (i & 0xffffffffULL); }
        bool try_push(uint64_t v) {
            uint64_t ft = free_head.load(std::memory_order_acquire);
            uint64_t idx;
            for (;;) {
                idx = ft & 0xffffffffULL;
                if (idx == 0xffffffffULL) return false;
                uint64_t nxt = nexts[idx].load(std::memory_order_acquire);
                if (free_head.compare_exchange_weak(ft, pack((ft >> 32) + 1, nxt), std::memory_order_acq_rel, std::memory_order_acquire)) break;
            }
            buf[idx] = v;
            uint64_t ht = head.load(std::memory_order_acquire);
            for (;;) {
                nexts[idx].store(ht & 0xffffffffULL, std::memory_order_release);
                if (head.compare_exchange_weak(ht, pack((ht >> 32) + 1, idx), std::memory_order_acq_rel, std::memory_order_acquire)) return true;
            }
        }
        bool try_pop(uint64_t &out) {
            uint64_t ht = head.load(std::memory_order_acquire);
            for (;;) {
                uint64_t idx = ht & 0xffffffffULL;
                if (idx == 0xffffffffULL) return false;
                uint64_t nxt = nexts[idx].load(std::memory_order_acquire);
                if (head.compare_exchange_weak(ht, pack((ht >> 32) + 1, nxt), std::memory_order_acq_rel, std::memory_order_acquire)) {
                    out = buf[idx];
                    uint64_t ft = free_head.load(std::memory_order_acquire);
                    for (;;) {
                        nexts[idx].store(ft & 0xffffffffULL, std::memory_order_release);
                        if (free_head.compare_exchange_weak(ft, pack((ft >> 32) + 1, idx), std::memory_order_acq_rel, std::memory_order_acquire)) return true;
                    }
                }
            }
        }
    } st(1024);
    constexpr uint64_t n_st = 150000;
    std::atomic<uint64_t> rem_st{n_st};
    t0 = now_ns();
    {
        std::thread p0([&]{ for (uint64_t i = 1; i <= n_st / 2; ++i) while (!st.try_push(i)) {} });
        std::thread p1([&]{ for (uint64_t i = 1; i <= n_st / 2; ++i) while (!st.try_push(i)) {} });
        auto cons = [&]{ uint64_t v = 0; while (rem_st.load(std::memory_order_acquire) != 0) if (st.try_pop(v)) rem_st.fetch_sub(1, std::memory_order_acq_rel); };
        std::thread c0(cons), c1(cons);
        p0.join(); p1.join(); c0.join(); c1.join();
    }
    std::printf("atomic_stack_2p2c ops=%llu ns=%llu\n", (unsigned long long)n_st, (unsigned long long)(now_ns() - t0));

    // 14. work_stealing_deque 1O3T (Chase-Lev)
    struct Wsd {
        alignas(64) std::atomic<int64_t> top{0};
        alignas(64) std::atomic<int64_t> bottom{0};
        uint64_t cap, mask;
        std::vector<std::atomic<uint64_t>> buf;
        explicit Wsd(uint64_t c) : cap(c), mask(c - 1), buf(c) {}
        bool push_bottom(uint64_t x) {
            int64_t b = bottom.load(std::memory_order_relaxed);
            int64_t t = top.load(std::memory_order_acquire);
            if (b - t >= (int64_t)cap) return false;
            buf[(uint64_t)b & mask].store(x, std::memory_order_relaxed);
            bottom.store(b + 1, std::memory_order_release);
            return true;
        }
        bool pop_bottom(uint64_t &out) {
            int64_t b = bottom.load(std::memory_order_relaxed) - 1;
            bottom.store(b, std::memory_order_relaxed);
            std::atomic_thread_fence(std::memory_order_seq_cst);
            int64_t t = top.load(std::memory_order_relaxed);
            if (t <= b) {
                out = buf[(uint64_t)b & mask].load(std::memory_order_relaxed);
                if (t == b) {
                    int64_t exp = t;
                    bool won = top.compare_exchange_strong(exp, t + 1, std::memory_order_seq_cst, std::memory_order_relaxed);
                    bottom.store(b + 1, std::memory_order_relaxed);
                    return won;
                }
                return true;
            }
            bottom.store(b + 1, std::memory_order_relaxed);
            return false;
        }
        bool steal(uint64_t &out) {
            int64_t t = top.load(std::memory_order_acquire);
            std::atomic_thread_fence(std::memory_order_seq_cst);
            int64_t b = bottom.load(std::memory_order_acquire);
            if (t < b) {
                out = buf[(uint64_t)t & mask].load(std::memory_order_relaxed);
                int64_t exp = t;
                return top.compare_exchange_strong(exp, t + 1, std::memory_order_seq_cst, std::memory_order_relaxed);
            }
            return false;
        }
    } dq(1024);
    constexpr uint64_t n_ws = 150000;
    std::atomic<uint64_t> rem_ws{n_ws};
    t0 = now_ns();
    {
        std::thread owner([&]{
            uint64_t v = 0;
            for (uint64_t i = 1; i <= n_ws; ++i) {
                while (!dq.push_bottom(i)) { if (dq.pop_bottom(v)) rem_ws.fetch_sub(1, std::memory_order_acq_rel); }
                if ((i & 3) == 0 && dq.pop_bottom(v)) rem_ws.fetch_sub(1, std::memory_order_acq_rel);
            }
            while (rem_ws.load(std::memory_order_acquire) != 0) if (dq.pop_bottom(v)) rem_ws.fetch_sub(1, std::memory_order_acq_rel);
        });
        auto thief = [&]{ uint64_t v = 0; while (rem_ws.load(std::memory_order_acquire) != 0) if (dq.steal(v)) rem_ws.fetch_sub(1, std::memory_order_acq_rel); };
        std::thread t1(thief), t2(thief), t3(thief);
        owner.join(); t1.join(); t2.join(); t3.join();
    }
    std::printf("work_stealing_deque_1o3t ops=%llu ns=%llu\n", (unsigned long long)n_ws, (unsigned long long)(now_ns() - t0));

    // 15. concurrent_map_u64 mixed 4T
    struct CMapSlot { std::atomic<uint64_t> state{0}, key{0}, val{0}; };
    struct CMap {
        uint64_t cap, mask;
        std::atomic<uint64_t> count{0};
        std::vector<CMapSlot> slots;
        explicit CMap(uint64_t c) : cap(c), mask(c - 1), slots(c) {}
        static uint64_t hash(uint64_t x) {
            uint64_t z = x + 11400714819323198485ULL;
            z = (z ^ (z >> 30)) * 13787848793156543929ULL;
            z = (z ^ (z >> 27)) * 10723151780598845931ULL;
            return z ^ (z >> 31);
        }
        bool insert(uint64_t key, uint64_t val) {
            uint64_t h = hash(key);
            for (uint64_t retries = 0; retries < 1024; ++retries) {
                uint64_t first_tomb = cap;
                bool restarted = false;
                for (uint64_t step = 0; step < cap; ++step) {
                    uint64_t idx = (h + step) & mask;
                    uint64_t st = slots[idx].state.load(std::memory_order_acquire);
                    if (st == 1) { restarted = true; break; }
                    if (st == 2) {
                        if (slots[idx].key.load(std::memory_order_acquire) == key) {
                            uint64_t exp = 2;
                            if (slots[idx].state.compare_exchange_strong(exp, 1, std::memory_order_acq_rel, std::memory_order_acquire)) {
                                if (slots[idx].key.load(std::memory_order_relaxed) == key) {
                                    slots[idx].val.store(val, std::memory_order_relaxed);
                                    slots[idx].state.store(2, std::memory_order_release);
                                    return true;
                                }
                                slots[idx].state.store(2, std::memory_order_release);
                            }
                            restarted = true; break;
                        }
                    } else if (st == 3) {
                        if (first_tomb == cap) first_tomb = idx;
                    } else {
                        uint64_t tgt = first_tomb < cap ? first_tomb : idx;
                        uint64_t exp = first_tomb < cap ? 3 : 0;
                        if (slots[tgt].state.compare_exchange_strong(exp, 1, std::memory_order_acq_rel, std::memory_order_acquire)) {
                            slots[tgt].key.store(key, std::memory_order_relaxed);
                            slots[tgt].val.store(val, std::memory_order_relaxed);
                            slots[tgt].state.store(2, std::memory_order_release);
                            count.fetch_add(1, std::memory_order_acq_rel);
                            return true;
                        }
                        restarted = true; break;
                    }
                }
                if (!restarted && first_tomb < cap) {
                    uint64_t exp = 3;
                    if (slots[first_tomb].state.compare_exchange_strong(exp, 1, std::memory_order_acq_rel, std::memory_order_acquire)) {
                        slots[first_tomb].key.store(key, std::memory_order_relaxed);
                        slots[first_tomb].val.store(val, std::memory_order_relaxed);
                        slots[first_tomb].state.store(2, std::memory_order_release);
                        count.fetch_add(1, std::memory_order_acq_rel);
                        return true;
                    }
                } else if (!restarted) return false;
            }
            return false;
        }
        bool get(uint64_t key, uint64_t &out) {
            uint64_t h = hash(key);
            for (uint64_t step = 0; step < cap; ++step) {
                uint64_t idx = (h + step) & mask;
                uint64_t st = slots[idx].state.load(std::memory_order_acquire);
                if (st == 0) return false;
                if (st == 2 && slots[idx].key.load(std::memory_order_acquire) == key) {
                    uint64_t v = slots[idx].val.load(std::memory_order_acquire);
                    if (slots[idx].state.load(std::memory_order_acquire) == 2 &&
                        slots[idx].key.load(std::memory_order_acquire) == key) { out = v; return true; }
                }
            }
            return false;
        }
        bool remove(uint64_t key, uint64_t &out) {
            uint64_t h = hash(key);
            for (uint64_t step = 0; step < cap; ++step) {
                uint64_t idx = (h + step) & mask;
                uint64_t st = slots[idx].state.load(std::memory_order_acquire);
                if (st == 0) return false;
                if (st == 2 && slots[idx].key.load(std::memory_order_acquire) == key) {
                    uint64_t exp = 2;
                    if (slots[idx].state.compare_exchange_strong(exp, 1, std::memory_order_acq_rel, std::memory_order_acquire)) {
                        if (slots[idx].key.load(std::memory_order_relaxed) == key) {
                            out = slots[idx].val.load(std::memory_order_relaxed);
                            slots[idx].state.store(3, std::memory_order_release);
                            count.fetch_sub(1, std::memory_order_acq_rel);
                            return true;
                        }
                        slots[idx].state.store(2, std::memory_order_release);
                    }
                }
            }
            return false;
        }
    } mp(4096);
    constexpr uint64_t n_cm = 200000;
    std::atomic<uint64_t> cm_sink{0};
    t0 = now_ns();
    {
        std::vector<std::thread> ts;
        for (uint64_t tid = 0; tid < 4; ++tid)
            ts.emplace_back([&, tid]{
                uint64_t acc = 0, v = 0;
                for (uint64_t i = 0; i < n_cm / 4; ++i) {
                    uint64_t key = (tid * 257 + i) & 1023;
                    uint64_t mode = i & 7;
                    if (mode == 0) mp.insert(key, i);
                    else if (mode == 1) { if (mp.remove(key, v)) acc += v; }
                    else { if (mp.get(key, v)) acc += v; }
                }
                cm_sink.fetch_add(acc, std::memory_order_relaxed);
            });
        for (auto &t : ts) t.join();
    }
    std::printf("concurrent_map_u64_mixed ops=%llu ns=%llu\n", (unsigned long long)n_cm, (unsigned long long)(now_ns() - t0));
    return 0;
}
