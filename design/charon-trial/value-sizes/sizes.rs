pub struct Held {
    pub value: Option<u64>,
    pub count: u64,
}
pub struct Buffer {
    pub bytes: Vec<u8>,
    pub count: u64,
}

pub fn set(held: &mut Held, value: Option<u64>) {
    held.value = value;
}
pub fn push(buffer: &mut Buffer, byte: u8) {
    buffer.bytes.push(byte);
}
pub fn store(narrow: &mut Option<u8>, other: &mut u8, value: Option<u8>) {
    *narrow = value;
}
pub fn pair(x: (u64, u32), count: &mut u32) -> u64 {
    let kept = x;
    store_one(count);
    kept.0
}
pub fn store_one(count: &mut u32) {
    *count = 1;
}
