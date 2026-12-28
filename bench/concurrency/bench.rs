// SPDX-License-Identifier: Apache-2.0
// Rust reference benchmark for Whisky vs C++20 vs Rust comparison.
use std::cell::UnsafeCell;
use std::sync::atomic::{fence, AtomicBool, AtomicI64, AtomicU64, Ordering};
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

    // 10. atomic_flag 4T spinlock
    let n_fl: u64 = 100_000;
    let fl = Arc::new((AtomicBool::new(false), AtomicU64::new(0)));
    let t0 = Instant::now();
    let hs: Vec<_> = (0..4).map(|_| {
        let s = fl.clone();
        thread::spawn(move || for _ in 0..(n_fl / 4) {
            while s.0.swap(true, Ordering::AcqRel) {}
            let v = s.1.load(Ordering::Relaxed);
            s.1.store(v.wrapping_add(1), Ordering::Relaxed);
            s.0.store(false, Ordering::Release);
        })
    }).collect();
    for h in hs { h.join().unwrap(); }
    println!("atomic_flag_4t_spin ops={} ns={}", n_fl, t0.elapsed().as_nanos());

    // 11. atomic_bitset 4T
    let n_bs: u64 = 200_000;
    let bs = Arc::new((0..16).map(|_| AtomicU64::new(0)).collect::<Vec<_>>());
    let t0 = Instant::now();
    let hs: Vec<_> = (0..4).map(|tid: u64| {
        let b = bs.clone();
        thread::spawn(move || for i in 0..(n_bs / 4) {
            let bit = (tid.wrapping_mul(131).wrapping_add(i.wrapping_mul(17))) & 1023;
            let w = (bit >> 6) as usize;
            let m = 1u64 << (bit & 63);
            match i & 3 {
                0 => { b[w].fetch_or(m, Ordering::AcqRel); }
                1 => { b[w].fetch_and(!m, Ordering::AcqRel); }
                _ => { let _ = b[w].load(Ordering::Acquire) & m; }
            }
        })
    }).collect();
    for h in hs { h.join().unwrap(); }
    println!("atomic_bitset_4t ops={} ns={}", n_bs, t0.elapsed().as_nanos());

    // 12. seqlock read-heavy (1W + 3R)
    #[repr(align(64))]
    struct SeqLock32 { seq: AtomicU64, data: [AtomicU64; 4] }
    impl SeqLock32 {
        fn write(&self, a: u64, b: u64, c: u64, d: u64) {
            let s = self.seq.load(Ordering::Relaxed);
            self.seq.store(s.wrapping_add(1), Ordering::Relaxed);
            fence(Ordering::Release);
            self.data[0].store(a, Ordering::Relaxed);
            self.data[1].store(b, Ordering::Relaxed);
            self.data[2].store(c, Ordering::Relaxed);
            self.data[3].store(d, Ordering::Relaxed);
            self.seq.store(s.wrapping_add(2), Ordering::Release);
        }
        fn read(&self) -> u64 {
            loop {
                let s1 = self.seq.load(Ordering::Acquire);
                if (s1 & 1) != 0 { continue; }
                let a = self.data[0].load(Ordering::Relaxed);
                let _b = self.data[1].load(Ordering::Relaxed);
                let _c = self.data[2].load(Ordering::Relaxed);
                let d = self.data[3].load(Ordering::Relaxed);
                fence(Ordering::Acquire);
                if s1 == self.seq.load(Ordering::Relaxed) { return a ^ d; }
            }
        }
    }
    let n_sl_r: u64 = 200_000;
    let sl = Arc::new(SeqLock32 { seq: AtomicU64::new(0), data: [AtomicU64::new(0), AtomicU64::new(1), AtomicU64::new(2), AtomicU64::new(3)] });
    let sl_done = Arc::new(AtomicU64::new(0));
    let sl_sink = Arc::new(AtomicU64::new(0));
    let t0 = Instant::now();
    let sw = { let s = sl.clone(); let d = sl_done.clone(); thread::spawn(move || {
        let mut k = 1u64;
        while d.load(Ordering::Relaxed) < 3 { s.write(k, k + 1, k + 2, k + 3); k = k.wrapping_add(1); }
    })};
    let srs: Vec<_> = (0..3).map(|_| {
        let s = sl.clone(); let d = sl_done.clone(); let sk = sl_sink.clone();
        thread::spawn(move || {
            let mut acc = 0u64;
            for _ in 0..n_sl_r { acc = acc.wrapping_add(s.read()); }
            sk.fetch_add(acc, Ordering::Relaxed);
            d.fetch_add(1, Ordering::AcqRel);
        })
    }).collect();
    sw.join().unwrap();
    for h in srs { h.join().unwrap(); }
    println!("seqlock_read_heavy ops={} ns={}", n_sl_r * 3, t0.elapsed().as_nanos());

    // 13. atomic_stack 2P2C
    struct AtomicStack {
        head: CacheLineU64,
        free_head: CacheLineU64,
        nexts: Box<[AtomicU64]>,
        buf: Box<[UnsafeCell<u64>]>,
    }
    unsafe impl Sync for AtomicStack {}
    unsafe impl Send for AtomicStack {}
    impl AtomicStack {
        fn new(c: usize) -> Self {
            let nexts = (0..c).map(|i| AtomicU64::new(if i + 1 < c { (i + 1) as u64 } else { 0xffff_ffff })).collect::<Vec<_>>().into_boxed_slice();
            let buf = (0..c).map(|_| UnsafeCell::new(0u64)).collect::<Vec<_>>().into_boxed_slice();
            Self { head: CacheLineU64(AtomicU64::new(0xffff_ffff)), free_head: CacheLineU64(AtomicU64::new(0)), nexts, buf }
        }
        fn pack(g: u64, i: u64) -> u64 { (g << 32) | (i & 0xffff_ffff) }
        fn try_push(&self, v: u64) -> bool {
            let mut ft = self.free_head.0.load(Ordering::Acquire);
            let idx = loop {
                let i = ft & 0xffff_ffff;
                if i == 0xffff_ffff { return false; }
                let nxt = self.nexts[i as usize].load(Ordering::Acquire);
                match self.free_head.0.compare_exchange_weak(ft, Self::pack((ft >> 32).wrapping_add(1), nxt), Ordering::AcqRel, Ordering::Acquire) {
                    Ok(_) => break i as usize,
                    Err(x) => ft = x,
                }
            };
            unsafe { *self.buf[idx].get() = v; }
            let mut ht = self.head.0.load(Ordering::Acquire);
            loop {
                self.nexts[idx].store(ht & 0xffff_ffff, Ordering::Release);
                match self.head.0.compare_exchange_weak(ht, Self::pack((ht >> 32).wrapping_add(1), idx as u64), Ordering::AcqRel, Ordering::Acquire) {
                    Ok(_) => return true,
                    Err(x) => ht = x,
                }
            }
        }
        fn try_pop(&self) -> Option<u64> {
            let mut ht = self.head.0.load(Ordering::Acquire);
            loop {
                let i = ht & 0xffff_ffff;
                if i == 0xffff_ffff { return None; }
                let nxt = self.nexts[i as usize].load(Ordering::Acquire);
                match self.head.0.compare_exchange_weak(ht, Self::pack((ht >> 32).wrapping_add(1), nxt), Ordering::AcqRel, Ordering::Acquire) {
                    Ok(_) => {
                        let v = unsafe { *self.buf[i as usize].get() };
                        let mut ft = self.free_head.0.load(Ordering::Acquire);
                        loop {
                            self.nexts[i as usize].store(ft & 0xffff_ffff, Ordering::Release);
                            match self.free_head.0.compare_exchange_weak(ft, Self::pack((ft >> 32).wrapping_add(1), i), Ordering::AcqRel, Ordering::Acquire) {
                                Ok(_) => return Some(v),
                                Err(x) => ft = x,
                            }
                        }
                    }
                    Err(x) => ht = x,
                }
            }
        }
    }
    let n_st: u64 = 150_000;
    let st = Arc::new(AtomicStack::new(1024));
    let rem_st = Arc::new(AtomicU64::new(n_st));
    let t0 = Instant::now();
    let ps: Vec<_> = (0..2).map(|_| { let s = st.clone(); thread::spawn(move || for i in 1..=(n_st / 2) { while !s.try_push(i) {} }) }).collect();
    let cs: Vec<_> = (0..2).map(|_| { let s = st.clone(); let r = rem_st.clone(); thread::spawn(move || while r.load(Ordering::Acquire) != 0 { if s.try_pop().is_some() { r.fetch_sub(1, Ordering::AcqRel); } }) }).collect();
    for h in ps { h.join().unwrap(); }
    for h in cs { h.join().unwrap(); }
    println!("atomic_stack_2p2c ops={} ns={}", n_st, t0.elapsed().as_nanos());

    // 14. work_stealing_deque 1O3T (Chase-Lev)
    #[repr(align(64))] struct ClI64(AtomicI64);
    struct Wsd { top: ClI64, bottom: ClI64, cap: i64, mask: usize, buf: Box<[AtomicU64]> }
    impl Wsd {
        fn new(c: usize) -> Self {
            Self { top: ClI64(AtomicI64::new(0)), bottom: ClI64(AtomicI64::new(0)), cap: c as i64, mask: c - 1,
                   buf: (0..c).map(|_| AtomicU64::new(0)).collect::<Vec<_>>().into_boxed_slice() }
        }
        fn push_bottom(&self, x: u64) -> bool {
            let b = self.bottom.0.load(Ordering::Relaxed);
            let t = self.top.0.load(Ordering::Acquire);
            if b.wrapping_sub(t) >= self.cap { return false; }
            self.buf[(b as usize) & self.mask].store(x, Ordering::Relaxed);
            self.bottom.0.store(b.wrapping_add(1), Ordering::Release);
            true
        }
        fn pop_bottom(&self) -> Option<u64> {
            let b = self.bottom.0.load(Ordering::Relaxed).wrapping_sub(1);
            self.bottom.0.store(b, Ordering::Relaxed);
            fence(Ordering::SeqCst);
            let t = self.top.0.load(Ordering::Relaxed);
            if t <= b {
                let v = self.buf[(b as usize) & self.mask].load(Ordering::Relaxed);
                if t == b {
                    let won = self.top.0.compare_exchange(t, t.wrapping_add(1), Ordering::SeqCst, Ordering::Relaxed).is_ok();
                    self.bottom.0.store(b.wrapping_add(1), Ordering::Relaxed);
                    return if won { Some(v) } else { None };
                }
                Some(v)
            } else {
                self.bottom.0.store(b.wrapping_add(1), Ordering::Relaxed);
                None
            }
        }
        fn steal(&self) -> Option<u64> {
            let t = self.top.0.load(Ordering::Acquire);
            fence(Ordering::SeqCst);
            let b = self.bottom.0.load(Ordering::Acquire);
            if t < b {
                let v = self.buf[(t as usize) & self.mask].load(Ordering::Relaxed);
                if self.top.0.compare_exchange(t, t.wrapping_add(1), Ordering::SeqCst, Ordering::Relaxed).is_ok() { return Some(v); }
            }
            None
        }
    }
    let n_ws: u64 = 150_000;
    let dq = Arc::new(Wsd::new(1024));
    let rem_ws = Arc::new(AtomicU64::new(n_ws));
    let t0 = Instant::now();
    let owner = { let d = dq.clone(); let r = rem_ws.clone(); thread::spawn(move || {
        for i in 1..=n_ws {
            while !d.push_bottom(i) { if d.pop_bottom().is_some() { r.fetch_sub(1, Ordering::AcqRel); } }
            if (i & 3) == 0 && d.pop_bottom().is_some() { r.fetch_sub(1, Ordering::AcqRel); }
        }
        while r.load(Ordering::Acquire) != 0 { if d.pop_bottom().is_some() { r.fetch_sub(1, Ordering::AcqRel); } }
    })};
    let thieves: Vec<_> = (0..3).map(|_| { let d = dq.clone(); let r = rem_ws.clone(); thread::spawn(move || {
        while r.load(Ordering::Acquire) != 0 { if d.steal().is_some() { r.fetch_sub(1, Ordering::AcqRel); } }
    })}).collect();
    owner.join().unwrap();
    for h in thieves { h.join().unwrap(); }
    println!("work_stealing_deque_1o3t ops={} ns={}", n_ws, t0.elapsed().as_nanos());

    // 15. concurrent_map_u64 mixed 4T
    struct CMapSlot { state: AtomicU64, key: AtomicU64, val: AtomicU64 }
    struct CMap { cap: usize, mask: usize, count: AtomicU64, slots: Box<[CMapSlot]> }
    impl CMap {
        fn new(c: usize) -> Self {
            Self { cap: c, mask: c - 1, count: AtomicU64::new(0),
                   slots: (0..c).map(|_| CMapSlot { state: AtomicU64::new(0), key: AtomicU64::new(0), val: AtomicU64::new(0) }).collect::<Vec<_>>().into_boxed_slice() }
        }
        fn hash(x: u64) -> u64 {
            let mut z = x.wrapping_add(11400714819323198485);
            z = (z ^ (z >> 30)).wrapping_mul(13787848793156543929);
            z = (z ^ (z >> 27)).wrapping_mul(10723151780598845931);
            z ^ (z >> 31)
        }
        fn insert(&self, key: u64, val: u64) -> bool {
            let h = Self::hash(key) as usize;
            for _ in 0..1024 {
                let mut first_tomb = self.cap;
                let mut restarted = false;
                for step in 0..self.cap {
                    let idx = (h + step) & self.mask;
                    let st = self.slots[idx].state.load(Ordering::Acquire);
                    if st == 1 { restarted = true; break; }
                    if st == 2 {
                        if self.slots[idx].key.load(Ordering::Acquire) == key {
                            if self.slots[idx].state.compare_exchange(2, 1, Ordering::AcqRel, Ordering::Acquire).is_ok() {
                                if self.slots[idx].key.load(Ordering::Relaxed) == key {
                                    self.slots[idx].val.store(val, Ordering::Relaxed);
                                    self.slots[idx].state.store(2, Ordering::Release);
                                    return true;
                                }
                                self.slots[idx].state.store(2, Ordering::Release);
                            }
                            restarted = true; break;
                        }
                    } else if st == 3 {
                        if first_tomb == self.cap { first_tomb = idx; }
                    } else {
                        let (tgt, exp) = if first_tomb < self.cap { (first_tomb, 3) } else { (idx, 0) };
                        if self.slots[tgt].state.compare_exchange(exp, 1, Ordering::AcqRel, Ordering::Acquire).is_ok() {
                            self.slots[tgt].key.store(key, Ordering::Relaxed);
                            self.slots[tgt].val.store(val, Ordering::Relaxed);
                            self.slots[tgt].state.store(2, Ordering::Release);
                            self.count.fetch_add(1, Ordering::AcqRel);
                            return true;
                        }
                        restarted = true; break;
                    }
                }
                if !restarted && first_tomb < self.cap {
                    if self.slots[first_tomb].state.compare_exchange(3, 1, Ordering::AcqRel, Ordering::Acquire).is_ok() {
                        self.slots[first_tomb].key.store(key, Ordering::Relaxed);
                        self.slots[first_tomb].val.store(val, Ordering::Relaxed);
                        self.slots[first_tomb].state.store(2, Ordering::Release);
                        self.count.fetch_add(1, Ordering::AcqRel);
                        return true;
                    }
                } else if !restarted { return false; }
            }
            false
        }
        fn get(&self, key: u64) -> Option<u64> {
            let h = Self::hash(key) as usize;
            for step in 0..self.cap {
                let idx = (h + step) & self.mask;
                let st = self.slots[idx].state.load(Ordering::Acquire);
                if st == 0 { return None; }
                if st == 2 && self.slots[idx].key.load(Ordering::Acquire) == key {
                    let v = self.slots[idx].val.load(Ordering::Acquire);
                    if self.slots[idx].state.load(Ordering::Acquire) == 2 &&
                       self.slots[idx].key.load(Ordering::Acquire) == key { return Some(v); }
                }
            }
            None
        }
        fn remove(&self, key: u64) -> Option<u64> {
            let h = Self::hash(key) as usize;
            for step in 0..self.cap {
                let idx = (h + step) & self.mask;
                let st = self.slots[idx].state.load(Ordering::Acquire);
                if st == 0 { return None; }
                if st == 2 && self.slots[idx].key.load(Ordering::Acquire) == key {
                    if self.slots[idx].state.compare_exchange(2, 1, Ordering::AcqRel, Ordering::Acquire).is_ok() {
                        if self.slots[idx].key.load(Ordering::Relaxed) == key {
                            let v = self.slots[idx].val.load(Ordering::Relaxed);
                            self.slots[idx].state.store(3, Ordering::Release);
                            self.count.fetch_sub(1, Ordering::AcqRel);
                            return Some(v);
                        }
                        self.slots[idx].state.store(2, Ordering::Release);
                    }
                }
            }
            None
        }
    }
    let n_cm: u64 = 200_000;
    let mp = Arc::new(CMap::new(4096));
    let cm_sink = Arc::new(AtomicU64::new(0));
    let t0 = Instant::now();
    let hs: Vec<_> = (0..4).map(|tid: u64| {
        let m = mp.clone(); let sk = cm_sink.clone();
        thread::spawn(move || {
            let mut acc = 0u64;
            for i in 0..(n_cm / 4) {
                let key = (tid.wrapping_mul(257).wrapping_add(i)) & 1023;
                match i & 7 {
                    0 => { m.insert(key, i); }
                    1 => { if let Some(v) = m.remove(key) { acc = acc.wrapping_add(v); } }
                    _ => { if let Some(v) = m.get(key) { acc = acc.wrapping_add(v); } }
                }
            }
            sk.fetch_add(acc, Ordering::Relaxed);
        })
    }).collect();
    for h in hs { h.join().unwrap(); }
    println!("concurrent_map_u64_mixed ops={} ns={}", n_cm, t0.elapsed().as_nanos());
}
