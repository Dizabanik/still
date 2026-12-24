trait Codec {
    type Item;
    fn encode(value: i64) -> Self::Item;
    fn checksum(item: Self::Item) -> i64;
}

struct ByteCodec;
impl Codec for ByteCodec {
    type Item = u8;
    fn encode(value: i64) -> u8 { (value & 255) as u8 }
    fn checksum(value: u8) -> i64 { i64::from(value) }
}

struct IntegerCodec;
impl Codec for IntegerCodec {
    type Item = i64;
    fn encode(value: i64) -> i64 { value }
    fn checksum(value: i64) -> i64 { value }
}

struct FloatCodec;
impl Codec for FloatCodec {
    type Item = f64;
    fn encode(value: i64) -> f64 { (value as f64) * 0.25 }
    fn checksum(value: f64) -> i64 { (value * 4.0) as i64 }
}

#[repr(C)]
struct Record { a: i64, b: i64, c: i64, d: i64 }
const _: () = assert!(std::mem::size_of::<Record>() == 32);
struct RecordCodec;
impl Codec for RecordCodec {
    type Item = Record;
    fn encode(value: i64) -> Record {
        Record { a: value, b: value ^ 43690, c: (value * 3) & 65535, d: 65535 - value }
    }
    fn checksum(value: Record) -> i64 { value.a + 3 * value.b + 5 * value.c + 7 * value.d }
}

fn exercise<C: Codec>(count: i64, seed: i64, reserve: bool, batches: i64) -> i64 {
    let mut total = 0;
    for batch in 0..batches {
        let mut values = Vec::new();
        if reserve { values.reserve_exact(count as usize); }
        for i in 0..count {
            let raw = (i * 17 + seed + (batch & 3)) & 65535;
            values.push(C::encode(raw));
        }
        for i in (1..=count).rev() {
            total = (total + i * C::checksum(values.pop().unwrap())) & 2147483647;
        }
        if !values.is_empty() { return -1; }
    }
    total
}

fn input(i: usize) -> i64 {
    std::env::args().nth(i).unwrap().parse().unwrap()
}

fn main() {
    let count = input(1);
    let seed = input(2);
    let reserve = input(3) != 0;
    let batches = input(5);
    let total = match input(4) {
        0 => exercise::<ByteCodec>(count, seed, reserve, batches),
        1 => exercise::<IntegerCodec>(count, seed, reserve, batches),
        2 => exercise::<FloatCodec>(count, seed, reserve, batches),
        3 => exercise::<RecordCodec>(count, seed, reserve, batches),
        _ => -1,
    };
    if total < 0 { std::process::exit(1); }
    println!("{} {}", total, count * batches);
}
