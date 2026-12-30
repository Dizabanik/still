// SPDX-License-Identifier: Apache-2.0
// Rust reference suite for bench/proof_opt (identical algorithms & checksums).
use std::time::Instant;

fn fill_const_helper(buf: &mut [u8], v: u8) {
    buf.fill(v);
}

fn reverse_copy_rs(src: &[u8], dst: &mut [u8]) {
    let n = dst.len();
    for i in 0..n {
        dst[i] = src[n - 1 - i];
    }
}

fn linear_fill_sum_rs(buf: &mut [u64]) -> u64 {
    for i in 0..buf.len() {
        buf[i] = (i as u64) * 3 + 7;
    }
    let mut acc = 0u64;
    for &x in buf.iter() {
        acc = acc.wrapping_add(x);
    }
    acc
}

fn diamond_fill_rs(buf: &mut [u8]) {
    for i in 0..buf.len() {
        buf[i] = if i < 4096 { 1 } else { 2 };
    }
}

fn vec_reserved_push_pop_rs(v: &mut Vec<i64>, seed: i64) -> u64 {
    let mut acc = 0i64;
    for k in 0..8i64 {
        v.push(seed.wrapping_add(k));
    }
    for _ in 0..8 {
        if let Some(x) = v.pop() {
            acc = acc.wrapping_add(x);
        }
    }
    acc as u64
}

fn helper_fill_read_rs(buf: &mut [u8], v: u8) -> u64 {
    fill_const_helper(buf, v);
    (buf[0] as u64) + (buf[1024] as u64) + (buf[4095] as u64) + (buf[8191] as u64)
}

fn main() {
    const N: usize = 8192;
    let src: Vec<u8> = (0..N).map(|i| (i & 255) as u8).collect();
    let mut dst = vec![0u8; N];
    let mut u64v = vec![0u64; N];

    let t0 = Instant::now();
    let mut chk1 = 0u64;
    for r in 0..20000u64 {
        reverse_copy_rs(&src, &mut dst);
        chk1 = chk1.wrapping_add(dst[(r & 8191) as usize] as u64);
    }
    println!("slice_reverse_copy ns={} chk={}", t0.elapsed().as_nanos(), chk1);

    let t0 = Instant::now();
    let mut chk2 = 0u64;
    for _ in 0..10000u64 {
        chk2 = chk2.wrapping_add(linear_fill_sum_rs(&mut u64v));
    }
    println!("slice_linear_fill_sum ns={} chk={}", t0.elapsed().as_nanos(), chk2);

    let t0 = Instant::now();
    let mut chk3 = 0u64;
    for r in 0..20000u64 {
        diamond_fill_rs(&mut dst);
        chk3 = chk3.wrapping_add(dst[(r & 8191) as usize] as u64);
    }
    println!("slice_diamond_fill ns={} chk={}", t0.elapsed().as_nanos(), chk3);

    let mut pv = Vec::with_capacity(16);
    let t0 = Instant::now();
    let mut chk4 = 0u64;
    for r in 0..500000u64 {
        chk4 = chk4.wrapping_add(vec_reserved_push_pop_rs(&mut pv, r as i64));
    }
    println!("vec_reserved_push_pop ns={} chk={}", t0.elapsed().as_nanos(), chk4);

    let t0 = Instant::now();
    let mut chk5 = 0u64;
    for r in 0..20000u64 {
        chk5 = chk5.wrapping_add(helper_fill_read_rs(&mut dst, (r & 255) as u8));
    }
    println!("forall_helper_fill ns={} chk={}", t0.elapsed().as_nanos(), chk5);
}
