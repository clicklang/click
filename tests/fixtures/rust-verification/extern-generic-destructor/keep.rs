pub struct Slot {
    pub item: Box<u64>,
    pub tag: u32,
}

pub fn keep<T>(x: T) {
    let _ = x;
}

pub fn hand_over(slot: Slot) -> u32 {
    keep(slot);
    3
}
