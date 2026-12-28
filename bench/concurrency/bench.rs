// SPDX-License-Identifier: Apache-2.0
// Rust reference benchmark for Whisky vs C++20 vs Rust comparison.
use std::cell::UnsafeCell;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Instant;

#[repr(align(64))]
struct CacheLineU64(AtomicU64);

struct UnpaddedPair {
    a: AtomicU64,
    b: AtomicU64,
}

struct PaddedPair {
    a: CacheLineU64,
    b: CacheLineU64,
}

struct SpscRing {
    tail: CacheLineU64,
    head: CacheLineU64,
    mask: usize,
    cap: usize,
    buf: Box<[UnsafeCell<u64>]>,
}
unsafe impl Sync for SpscRing {}
unsafe impl Send for SpscRing {}

impl SpscRing {
    fn new(cap: usize) -> Self {
        let v: Vec<UnsafeCell<u64>> = (0..cap).map(|_| UnsafeCell::new(0)).collect();
        Self {
            tail: CacheLineU64(AtomicU64::new(0)),
            head: CacheLineU64(AtomicU64::new(0)),
            mask: cap - 1,
            cap,
            buf: v.into_boxed_slice(),
        }
    }
    fn try_push(&self, x: u64, head_cache: &mut usize) -> bool {
        let t = self.tail.0.load(Ordering::Relaxed) as usize;
        if t.wrapping_sub(*head_cache) >= self.cap {
            *head_cache = self.head.0.load(Ordering::Acquire) as usize;
            if t.wrapping_sub(*head_cache) >= self.cap {
                return false;
            }
        }
        unsafe { *self.buf[t & self.mask].get() = x; }
        self.tail.0.store(t.wrapping_add(1) as u64, Ordering::Release);
        true
    }
    fn try_pop(&self, tail_cache: &mut usize) -> Option<u64> {
        let h = self.head.0.load(Ordering::Relaxed) as usize;
        if h == *tail_cache {
            *tail_cache = self.tail.0.load(Ordering::Acquire) as usize;
            if h == *tail_cache {
                return None;
            }
        }
        let v = unsafe { *self.buf[h & self.mask].get() };
        self.head.0.store(h.wrapping_add(1) as u64, Ordering::Release);
        Some(v)
    }
}

#[repr(align(64))]
struct VyukovSlot {
    seq: AtomicU64,
    data: UnsafeCell<u64>,
}
unsafe impl Sync for VyukovSlot {}
unsafe impl Send for VyukovSlot {}

struct MpscQueue {
    enq_pos: CacheLineU64,
    mask: u64,
    buf: Box<[VyukovSlot]>,
}
unsafe impl Sync for MpscQueue {}
unsafe impl Send for MpscQueue {}

impl MpscQueue {
    fn new(cap: usize) -> Self {
        let buf = (0..cap).map(|i| VyukovSlot {
            seq: AtomicU64::new(i as u64),
            data: UnsafeCell::new(0),
        }).collect::<Vec<_>>().into_boxed_slice();
        Self {
            enq_pos: CacheLineU64(AtomicU64::new(0)),
            mask: (cap - 1) as u64,
            buf,
        }
    }
    fn try_push(&self, x: u64) -> bool {
        loop {
            let pos = self.enq_pos.0.load(Ordering::Relaxed);
            let cell = &self.buf[(pos & self.mask) as usize];
            let seq = cell.seq.load(Ordering::Acquire);
            let diff = seq.wrapping_sub(pos);
            if diff == 0 {
                if self.enq_pos.0.compare_exchange_weak(pos, pos.wrapping_add(1), Ordering::AcqRel, Ordering::Relaxed).is_ok() {
                    unsafe { *cell.data.get() = x; }
                    cell.seq.store(pos.wrapping_add(1), Ordering::Release);
                    return true;
                }
            } else if (diff >> 63) != 0 {
                return false;
            }
        }
    }
    fn try_pop(&self, deq_pos: &mut u64) -> Option<u64> {
        let pos = *deq_pos;
        let cell = &self.buf[(pos & self.mask) as usize];
        let seq = cell.seq.load(Ordering::Acquire);
        let diff = seq.wrapping_sub(pos.wrapping_add(1));
        if diff == 0 {
            let v = unsafe { *cell.data.get() };
            cell.seq.store(pos.wrapping_add(self.mask + 1), Ordering::Release);
            *deq_pos = pos.wrapping_add(1);
            Some(v)
        } else {
            None
        }
    }
}

struct MpmcQueue {
    enq_pos: CacheLineU64,
    deq_pos: CacheLineU64,
    mask: u64,
    buf: Box<[VyukovSlot]>,
}
unsafe impl Sync for MpmcQueue {}
unsafe impl Send for MpmcQueue {}

impl MpmcQueue {
    fn new(cap: usize) -> Self {
        let buf = (0..cap).map(|i| VyukovSlot {
            seq: AtomicU64::new(i as u64),
            data: UnsafeCell::new(0),
        }).collect::<Vec<_>>().into_boxed_slice();
        Self {
            enq_pos: CacheLineU64(AtomicU64::new(0)),
            deq_pos: CacheLineU64(AtomicU64::new(0)),
            mask: (cap - 1) as u64,
            buf,
        }
    }
    fn try_push(&self, x: u64) -> bool {
        loop {
            let pos = self.enq_pos.0.load(Ordering::Relaxed);
            let cell = &self.buf[(pos & self.mask) as usize];
            let seq = cell.seq.load(Ordering::Acquire);
            let diff = seq.wrapping_sub(pos);
            if diff == 0 {
                if self.enq_pos.0.compare_exchange_weak(pos, pos.wrapping_add(1), Ordering::AcqRel, Ordering::Relaxed).is_ok() {
                    unsafe { *cell.data.get() = x; }
                    cell.seq.store(pos.wrapping_add(1), Ordering::Release);
                    return true;
                }
            } else if (diff >> 63) != 0 {
                return false;
            }
        }
    }
    fn try_pop(&self) -> Option<u64> {
        loop {
            let pos = self.deq_pos.0.load(Ordering::Relaxed);
            let cell = &self.buf[(pos & self.mask) as usize];
            let seq = cell.seq.load(Ordering::Acquire);
            let diff = seq.wrapping_sub(pos.wrapping_add(1));
            if diff == 0 {
                if self.deq_pos.0.compare_exchange_weak(pos, pos.wrapping_add(1), Ordering::AcqRel, Ordering::Relaxed).is_ok() {
                    let v = unsafe { *cell.data.get() };
                    cell.seq.store(pos.wrapping_add(self.mask + 1), Ordering::Release);
                    return Some(v);
                }
            } else if (diff >> 63) != 0 {
                return None;
            }
        }
    }
}

fn main() {
    let n_cnt: u64 = 200_000;
    let n_cas: u64 = 100_000;
    let n_fs: u64 = 1_000_000;
    let n_q: u64 = 400_000;
    let n_mpsc: u64 = 150_000;
    let n_mpmc: u64 = 150_000;

    let c1 = AtomicU64::new(0);
    let t0 = Instant::now();
    for _ in 0..n_cnt { c1.fetch_add(1, Ordering::AcqRel); }
    println!("atomic_counter_1t_acqrel ops={} ns={}", n_cnt, t0.elapsed().as_nanos());

    let c4 = Arc::new(AtomicU64::new(0));
    let t0 = Instant::now();
    let hs: Vec<_> = (0..4).map(|_| {
        let c = c4.clone();
        thread::spawn(move || for _ in 0..(n_cnt / 4) { c.fetch_add(1, Ordering::AcqRel); })
    }).collect();
    for h in hs { h.join().unwrap(); }
    println!("atomic_counter_4t_acqrel ops={} ns={}", n_cnt, t0.elapsed().as_nanos());

    let c4r = Arc::new(AtomicU64::new(0));
    let t0 = Instant::now();
    let hs: Vec<_> = (0..4).map(|_| {
        let c = c4r.clone();
        thread::spawn(move || for _ in 0..(n_cnt / 4) { c.fetch_add(1, Ordering::Relaxed); })
    }).collect();
    for h in hs { h.join().unwrap(); }
    println!("atomic_counter_4t_relaxed ops={} ns={}", n_cnt, t0.elapsed().as_nanos());

    let cas_t = Arc::new(AtomicU64::new(0));
    let t0 = Instant::now();
    let hs: Vec<_> = (0..4).map(|_| {
        let t = cas_t.clone();
        thread::spawn(move || for _ in 0..(n_cas / 4) {
            let mut cur = t.load(Ordering::Acquire);
            while t.compare_exchange_weak(cur, cur.wrapping_add(1), Ordering::AcqRel, Ordering::Acquire).is_err() {
                cur = t.load(Ordering::Acquire);
            }
        })
    }).collect();
    for h in hs { h.join().unwrap(); }
    println!("cas_contention_4t ops={} ns={}", n_cas, t0.elapsed().as_nanos());

    let up = Arc::new(UnpaddedPair { a: AtomicU64::new(0), b: AtomicU64::new(0) });
    let t0 = Instant::now();
    let u0 = up.clone(); let u1 = up.clone();
    let w0 = thread::spawn(move || for _ in 0..n_fs { u0.a.fetch_add(1, Ordering::Relaxed); });
    let w1 = thread::spawn(move || for _ in 0..n_fs { u1.b.fetch_add(1, Ordering::Relaxed); });
    w0.join().unwrap(); w1.join().unwrap();
    println!("false_sharing_unpadded ops={} ns={}", n_fs * 2, t0.elapsed().as_nanos());

    let pp = Arc::new(PaddedPair { a: CacheLineU64(AtomicU64::new(0)), b: CacheLineU64(AtomicU64::new(0)) });
    let t0 = Instant::now();
    let p0 = pp.clone(); let p1 = pp.clone();
    let w0 = thread::spawn(move || for _ in 0..n_fs { p0.a.0.fetch_add(1, Ordering::Relaxed); });
    let w1 = thread::spawn(move || for _ in 0..n_fs { p1.b.0.fetch_add(1, Ordering::Relaxed); });
    w0.join().unwrap(); w1.join().unwrap();
    println!("false_sharing_padded ops={} ns={}", n_fs * 2, t0.elapsed().as_nanos());

    let shards = Arc::new((0..4).map(|_| CacheLineU64(AtomicU64::new(0))).collect::<Vec<_>>());
    let t0 = Instant::now();
    let hs: Vec<_> = (0..4).map(|k| {
        let s = shards.clone();
        thread::spawn(move || for _ in 0..(n_cnt / 4) { s[k].0.fetch_add(1, Ordering::Relaxed); })
    }).collect();
    for h in hs { h.join().unwrap(); }
    println!("sharded_counter_4t ops={} ns={}", n_cnt, t0.elapsed().as_nanos());

    let q = Arc::new(SpscRing::new(1024));
    let t0 = Instant::now();
    let qp = q.clone();
    let p = thread::spawn(move || {
        let mut hc = 0usize;
        for i in 1..=n_q { while !qp.try_push(i, &mut hc) {} }
    });
    let qc = q.clone();
    let c = thread::spawn(move || {
        let mut tc = 0usize;
        let mut g = 0u64;
        while g < n_q { if qc.try_pop(&mut tc).is_some() { g += 1; } }
    });
    p.join().unwrap();
    c.join().unwrap();
    println!("spsc_ring_1p1c ops={} ns={}", n_q, t0.elapsed().as_nanos());

    let mq = Arc::new(MpscQueue::new(1024));
    let t0 = Instant::now();
    let ps: Vec<_> = (0..3).map(|_| {
        let q = mq.clone();
        thread::spawn(move || for i in 1..=(n_mpsc / 3) { while !q.try_push(i) {} })
    }).collect();
    let mc = mq.clone();
    let c = thread::spawn(move || {
        let mut dp = 0u64;
        let mut g = 0u64;
        while g < n_mpsc { if mc.try_pop(&mut dp).is_some() { g += 1; } }
    });
    for t in ps { t.join().unwrap(); }
    c.join().unwrap();
    println!("mpsc_queue_3p1c ops={} ns={}", n_mpsc, t0.elapsed().as_nanos());

    let mpq = Arc::new(MpmcQueue::new(1024));
    let rem = Arc::new(AtomicU64::new(n_mpmc));
    let t0 = Instant::now();
    let ps: Vec<_> = (0..2).map(|_| {
        let q = mpq.clone();
        thread::spawn(move || for i in 1..=(n_mpmc / 2) { while !q.try_push(i) {} })
    }).collect();
    let cs: Vec<_> = (0..2).map(|_| {
        let q = mpq.clone();
        let r = rem.clone();
        thread::spawn(move || while r.load(Ordering::Acquire) != 0 {
            if q.try_pop().is_some() { r.fetch_sub(1, Ordering::AcqRel); }
        })
    }).collect();
    for t in ps { t.join().unwrap(); }
    for t in cs { t.join().unwrap(); }
    println!("mpmc_queue_2p2c ops={} ns={}", n_mpmc, t0.elapsed().as_nanos());
}
