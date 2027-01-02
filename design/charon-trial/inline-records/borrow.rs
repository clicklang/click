use std::collections::VecDeque;

pub struct Drain {
    pub slot: Option<Box<u32>>,
}

impl Drop for Drain {
    fn drop(&mut self) {
        self.slot = None;
    }
}

pub fn append(v: &mut Vec<Drain>, d: Drain) {
    v.push(d);
}

pub fn enqueue(q: &mut VecDeque<Drain>, d: Drain) {
    q.push_back(d);
}

pub fn single(slot: Option<Box<u32>>) -> Vec<Drain> {
    let mut v = Vec::new();
    v.push(Drain { slot });
    v
}

pub fn get(v: &Vec<Drain>, i: usize) -> &Drain {
    &v[i]
}

pub fn get_mut(v: &mut Vec<Drain>, i: usize) -> &mut Drain {
    &mut v[i]
}

pub fn occupied(v: &Vec<Drain>, i: usize) -> bool {
    let d = &v[i];
    matches!(d.slot, Some(_))
}

pub fn take_at(v: &mut Vec<Drain>, i: usize) -> Option<Box<u32>> {
    let d = &mut v[i];
    d.slot.take()
}

pub fn round_trip(slot: Option<Box<u32>>) -> Option<Box<u32>> {
    let mut v = Vec::new();
    v.push(Drain { slot });
    let d = get_mut(&mut v, 0);
    d.slot.take()
}

#[derive(Clone, Copy)]
pub struct Row<T> {
    pub tag: u8,
    pub value: T,
}

pub fn tagged<T>(tag: u8, value: T) -> Vec<Row<T>> {
    let mut v = Vec::new();
    v.push(Row { tag, value });
    v
}

pub fn retag<T>(v: &mut Vec<Row<T>>, i: usize, tag: u8) {
    let d = &mut v[i];
    d.tag = tag;
}

pub fn tag_at(v: &Vec<Row<u32>>, i: usize) -> u8 {
    let d = &v[i];
    d.tag
}

pub fn append_copy(v: &mut Vec<Row<u32>>, row: Row<u32>) -> u8 {
    v.push(row);
    row.tag
}
