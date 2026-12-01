pub fn peek<T: Copy>(value: &T) -> T {
    *value
}

pub fn peek_u32(x: u32) -> u32 {
    let v = x;
    peek(&v)
}

pub fn peek_u64(x: u64) -> u64 {
    let v = x;
    peek(&v)
}
