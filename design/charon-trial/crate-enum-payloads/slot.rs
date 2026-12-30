pub enum Bit {
    Zero,
    One,
}

pub enum Slot<T> {
    Full(T),
    Free,
}

/// A crate enum and a generic instance inside another crate enum.
pub enum Cell {
    Plain(Bit),
    Spare(Bit),
    Nested(Slot<u32>),
    Empty,
}

pub enum Job {
    Ready(u32),
    Pending,
}

impl Drop for Job {
    fn drop(&mut self) {
        if let Job::Pending = self {
            panic!("pending job")
        }
    }
}

/// A field with its own destructor.
pub enum Entry {
    Queued(Job, u32),
    Done,
}

pub struct Tagged {
    pub bit: Bit,
    pub tag: u32,
}

pub fn wrap(b: Bit) -> Option<Bit> {
    Some(b)
}

pub fn clear(slot: &mut Option<Bit>) {
    *slot = None;
}

pub fn checked(b: Bit, ok: bool) -> Result<Bit, u32> {
    if ok { Ok(b) } else { Err(7) }
}

pub fn twice(b: Bit) -> Option<Option<Bit>> {
    Some(Some(b))
}

pub fn plain(b: Bit) -> Cell {
    Cell::Plain(b)
}

pub fn nested(s: Slot<u32>) -> Cell {
    Cell::Nested(s)
}

pub fn fill(b: Bit) -> Slot<Bit> {
    Slot::Full(b)
}

pub fn tagged(bit: Bit, tag: u32) -> Option<Tagged> {
    Some(Tagged { bit, tag })
}

pub fn keep(v: Vec<u32>) -> Option<Vec<u32>> {
    Some(v)
}

pub fn empty() -> Cell {
    Cell::Empty
}

pub fn finish(v: Vec<Entry>) {
    drop(v);
}
