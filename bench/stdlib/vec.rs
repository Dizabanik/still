fn input(i: usize) -> i64 {
    std::env::args().nth(i).unwrap().parse().unwrap()
}

fn main() {
    let count = input(1);
    let seed = input(2);
    let mut values = Vec::new();
    if input(3) != 0 { values.reserve_exact(count as usize); }
    for i in 0..count { values.push((i * 17 + seed) & 65535); }
    let mut total = 0;
    for i in (1..=count).rev() {
        total = (total + i * values.pop().unwrap()) & 2147483647;
    }
    println!("{} {}", total, values.len());
}
