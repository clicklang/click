pub struct Slot {
    pub item: Box<u64>,
    pub tag: u32,
}

pub fn store(b: Box<u64>) {
    let _ = b;
}

pub fn keep<T>(x: T) {
    let _ = x;
}

pub fn park(slot: Slot) {
    let _ = slot;
}

pub fn hand_over(b: Box<u64>, v: Vec<u32>, slot: Slot) -> u32 {
    store(b);
    keep(v);
    park(slot);
    3
}
