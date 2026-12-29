#[repr(C)]
pub struct Slot {
    pub value: Option<u32>,
    pub count: u32,
}

pub fn store(s: &mut Slot, n: u32) {
    s.value = Some(n);
}

pub fn store_count(s: &mut Slot, n: u32) {
    s.count = n;
}

pub fn take(s: &mut Slot) -> Option<u32> {
    s.value.take()
}

pub fn read(s: &Slot) -> Option<u32> {
    s.value
}

pub enum Mark<T> {
    Empty,
    Value(T),
}

#[repr(C)]
pub struct Frame {
    pub before: u32,
    pub mark: Mark<u32>,
    pub after: u32,
}

pub fn write(f: &mut Frame, n: u32) {
    f.mark = Mark::Value(n);
}

#[repr(C)]
pub struct Tiny {
    pub left: u8,
    pub mark: Mark<u8>,
    pub right: u8,
}

pub fn tiny(p: &mut Tiny, n: u8) {
    p.mark = Mark::Value(n);
}
