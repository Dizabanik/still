// SPDX-License-Identifier: Apache-2.0
// Rust reference suite for bench/systems (identical algorithms & checksums).
use std::collections::HashMap;
use std::time::Instant;

#[repr(C)]
#[derive(Clone, Copy)]
struct WideItem {
    key: i64,
    a: i64,
    b: i64,
    c: i64,
}

fn bench_dot_f32x8(a: &[f32], b: &[f32]) -> f32 {
    let mut acc = [0.0f32; 8];
    let mut i = 0;
    while i < a.len() {
        for k in 0..8 {
            acc[k] += a[i + k] * b[i + k];
        }
        i += 8;
    }
    ((acc[0] + acc[1]) + (acc[2] + acc[3])) + ((acc[4] + acc[5]) + (acc[6] + acc[7]))
}

fn bench_count_newlines(text: &[u8]) -> u64 {
    let mut cnt = 0u64;
    for &b in text {
        cnt += (b == b'\n') as u64;
    }
    cnt
}

fn bench_grayscale(rgb: &[u8], gray: &mut [u8]) {
    for (i, g) in gray.iter_mut().enumerate() {
        let r = rgb[3 * i] as u16;
        let gr = rgb[3 * i + 1] as u16;
        let b = rgb[3 * i + 2] as u16;
        *g = ((r * 77 + gr * 150 + b * 29) >> 8) as u8;
    }
}

fn bench_parse_csv(buf: &[u8]) -> u64 {
    let mut sum = 0u64;
    let mut val = 0u64;
    for &ch in buf {
        if ch == b',' {
            sum = sum.wrapping_add(val);
            val = 0;
        } else {
            val = val.wrapping_mul(10).wrapping_add((ch - b'0') as u64);
        }
    }
    sum.wrapping_add(val)
}

fn bench_matmul_128(a: &[f64], b: &[f64], c: &mut [f64]) {
    let n = 128usize;
    c.fill(0.0);
    for i in 0..n {
        let io = i * n;
        for k in 0..n {
            let aik = a[io + k];
            let ko = k * n;
            for j in 0..n {
                c[io + j] += aik * b[ko + j];
            }
        }
    }
}

fn main() {
    // 1. simd_dot_f32x8
    let dot_n = 65536usize;
    let dot_reps = 2000usize;
    let va: Vec<f32> = (0..dot_n).map(|i| (((i & 255) + 1) as f32) * 0.015625).collect();
    let vb: Vec<f32> = (0..dot_n).map(|i| ((((i * 3) & 255) + 1) as f32) * 0.0078125).collect();
    let mut dot_acc = 0.0f32;
    let t0 = Instant::now();
    for _ in 0..dot_reps {
        dot_acc += bench_dot_f32x8(&va, &vb);
    }
    println!("simd_dot_f32x8 ns={} chk={}", t0.elapsed().as_nanos(), dot_acc as i64);

    // 2. simd_newline_count
    let nl_n = 1048576usize;
    let nl_reps = 200usize;
    let text: Vec<u8> = (0..nl_n).map(|i| if i % 37 == 0 { b'\n' } else { b'x' }).collect();
    let mut nl_acc = 0u64;
    let t0 = Instant::now();
    for _ in 0..nl_reps {
        nl_acc = nl_acc.wrapping_add(bench_count_newlines(&text));
    }
    println!("simd_newline_count ns={} chk={}", t0.elapsed().as_nanos(), nl_acc);

    // 3. simd_grayscale_rgb
    let px_n = 65536usize;
    let px_reps = 500usize;
    let mut rgb = Vec::with_capacity(px_n * 3);
    for i in 0..px_n {
        rgb.push(((i * 7) & 255) as u8);
        rgb.push(((i * 13) & 255) as u8);
        rgb.push(((i * 19) & 255) as u8);
    }
    let mut gray = vec![0u8; px_n];
    let mut g_acc = 0u64;
    let t0 = Instant::now();
    for r in 0..px_reps {
        bench_grayscale(&rgb, &mut gray);
        g_acc = g_acc.wrapping_add(gray[r & 65535] as u64);
    }
    println!("simd_grayscale_rgb ns={} chk={}", t0.elapsed().as_nanos(), g_acc);

    // 4. hashmap_u64_mixed
    let hm_ins = 100000u64;
    let mut mp: HashMap<u64, u64> = HashMap::new();
    let mut hm_acc = 0u64;
    let t0 = Instant::now();
    for i in 0..hm_ins {
        mp.insert(i.wrapping_mul(2654435761) & 1048575, i);
    }
    for i in 0..(hm_ins * 2) {
        let k = (i % hm_ins).wrapping_mul(2654435761) & 1048575;
        if let Some(&v) = mp.get(&k) {
            hm_acc = hm_acc.wrapping_add(v);
        }
    }
    for i in 0..(hm_ins / 2) {
        if mp.remove(&(i.wrapping_mul(2654435761) & 1048575)).is_some() {
            hm_acc = hm_acc.wrapping_add(1);
        }
    }
    println!("hashmap_u64_mixed ns={} chk={}", t0.elapsed().as_nanos(), hm_acc);

    // 5. parse_u64_csv
    let csv_n = 200000u64;
    let csv_reps = 10usize;
    let mut csv = Vec::with_capacity((csv_n * 11) as usize);
    for i in 0..csv_n {
        if i > 0 { csv.push(b','); }
        let mut v = i.wrapping_mul(1103515245).wrapping_add(12345) & 99999999;
        let mut digs = [0u8; 20];
        let mut dc = 0usize;
        if v == 0 {
            digs[0] = b'0';
            dc = 1;
        } else {
            while v > 0 {
                digs[dc] = ((v % 10) as u8) + b'0';
                dc += 1;
                v /= 10;
            }
        }
        while dc > 0 {
            dc -= 1;
            csv.push(digs[dc]);
        }
    }
    let mut csv_acc = 0u64;
    let t0 = Instant::now();
    for _ in 0..csv_reps {
        csv_acc = csv_acc.wrapping_add(bench_parse_csv(&csv));
    }
    println!("parse_u64_csv ns={} chk={}", t0.elapsed().as_nanos(), csv_acc);

    // 6. matmul_f64_128
    let mm_sz = 16384usize;
    let mm_reps = 30usize;
    let ma: Vec<f64> = (0..mm_sz).map(|i| (((i & 63) + 1) as f64) * 0.015625).collect();
    let mb: Vec<f64> = (0..mm_sz).map(|i| ((((i * 5) & 63) + 1) as f64) * 0.015625).collect();
    let mut mc = vec![0.0f64; mm_sz];
    let mut mm_acc = 0.0f64;
    let t0 = Instant::now();
    for r in 0..mm_reps {
        bench_matmul_128(&ma, &mb, &mut mc);
        mm_acc += mc[r * 129];
    }
    println!("matmul_f64_128 ns={} chk={}", t0.elapsed().as_nanos(), mm_acc as i64);

    // 7. sort_wide_struct_200k
    let wn = 200000i64;
    let mut items = Vec::with_capacity(wn as usize);
    let mut ws = 12345i64;
    for i in 0..wn {
        ws = (ws.wrapping_mul(1103515245).wrapping_add(12345)) & 2147483647;
        items.push(WideItem { key: ws, a: i, b: i ^ 43690, c: ws ^ i });
    }
    let t0 = Instant::now();
    items.sort_unstable_by_key(|x| x.key);
    let dt_ws = t0.elapsed().as_nanos();
    let mut wchk = 0i64;
    for it in &items {
        wchk = (wchk.wrapping_mul(31).wrapping_add(it.key)) & 2147483647;
    }
    println!("sort_wide_struct_200k ns={} chk={}", dt_ws, wchk);
}
