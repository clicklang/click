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

pub fn note<T: Copy>(x: T) {
    let _ = x;
}

pub fn echo<T>(x: T) -> T {
    x
}

pub fn pass(slot: Slot) -> Slot {
    echo(slot)
}

pub fn hand_over(b: Box<u64>, v: Vec<u32>, slot: Slot) -> u32 {
    store(b);
    keep(v);
    park(slot);
    note(3u32);
    3
}
