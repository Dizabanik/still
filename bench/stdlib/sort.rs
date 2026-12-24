fn input(i: usize) -> i64 {
    std::env::args().nth(i).unwrap().parse().unwrap()
}

fn main() {
    let count = input(1);
    let mut state = input(2);
    let pattern = input(3);
    let mut values = Vec::with_capacity(count as usize);
    for i in 0..count {
        state = (state * 1103515245 + 12345) & 2147483647;
        values.push(match pattern { 1 => i, 2 => count - i, 3 => state % 8, _ => state });
    }
    if input(4) == 0 { values.sort_unstable(); }
    else { values.sort(); }
    let total = values.iter().fold(0, |sum, &value| (sum * 31 + value) & 2147483647);
    println!("{} {}", total, values.len());
}
