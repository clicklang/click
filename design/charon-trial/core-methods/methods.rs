pub fn smaller(a: u32, b: u32) -> u32 {
    a.min(b)
}

pub fn larger(a: i64, b: i64) -> i64 {
    a.max(b)
}

pub fn clamp_add(a: u32, b: u32) -> u32 {
    match a.checked_add(b) {
        Some(sum) => sum,
        None => 0,
    }
}

pub fn product(a: u32, b: u32) -> Option<u32> {
    a.checked_mul(b)
}

pub fn spend(a: u32, b: u32) -> u32 {
    match a.checked_sub(b) {
        Some(rest) => rest,
        None => 0,
    }
}

pub fn shortfall(have: u32, need: u32) -> u32 {
    need.saturating_sub(have)
}

pub fn byte_ring(a: u8, b: u8) -> u8 {
    a.wrapping_add(b)
}

pub fn sample_sum(a: i16, b: i16) -> i16 {
    a.saturating_add(b)
}

pub fn distance(a: i32, b: i32) -> u32 {
    a.abs_diff(b)
}

pub fn magnitude(a: i8) -> u8 {
    a.unsigned_abs()
}

pub fn fewer(a: usize, b: usize) -> usize {
    a.min(b)
}

pub fn or_default(o: Option<u32>) -> u32 {
    o.unwrap_or(7)
}

pub fn exchange(xs: &mut [u32], a: usize, b: usize) {
    xs.swap(a, b);
}

pub fn swap_bytes(bytes: &mut [u8]) {
    if bytes.len() >= 2 {
        bytes.swap(0, 1);
    }
}

pub fn reverse_three(xs: &mut [i64]) {
    xs.swap(0, 2);
}
