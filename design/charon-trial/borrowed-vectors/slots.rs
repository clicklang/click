pub fn read(v: &Vec<u32>, i: usize) -> u32 {
    let slot = &v[i];
    *slot
}

pub fn write(v: &mut Vec<u32>, i: usize, x: u32) {
    let slot = &mut v[i];
    *slot = x;
}

pub fn copy<C: Copy>(v: &Vec<C>, i: usize) -> C {
    let slot = &v[i];
    *slot
}

pub fn put<C: Copy>(slot: &mut C, value: C) {
    *slot = value;
}

pub fn replace<C: Copy>(v: &mut Vec<C>, i: usize, x: C) -> C {
    let slot = &mut v[i];
    put(slot, x);
    v[i]
}

pub fn occupied<T>(v: &Vec<Option<Box<T>>>, i: usize) -> bool {
    let slot = &v[i];
    match slot {
        Some(_) => true,
        None => false,
    }
}

pub fn take<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> Option<Box<T>> {
    let slot = &mut v[i];
    slot.take()
}

pub fn extract<T>(x: T) -> T {
    let mut v = Vec::new();
    v.push(Some(Box::new(x)));
    let slot = &mut v[0];
    let value = slot.take().unwrap();
    v.push(None);
    drop(v);
    *value
}

pub fn flag(v: &Vec<bool>, i: usize) -> bool {
    v[i]
}

pub fn dual(v: &Vec<u32>, i: usize, j: usize) -> bool {
    let a = &v[i];
    let b = &v[j];
    *a == *b
}

pub fn bypass(v: &mut Vec<u32>, i: usize, flag: bool) -> u32 {
    let slot = &mut v[i];
    if flag {
        *slot = 7;
    } else {
        v[i] = 3;
    }
    v[i]
}

pub fn snapshot(v: &mut Vec<u32>, mut i: usize, j: usize, x: u32) -> u32 {
    let r = &mut v[i];
    i = j;
    *r = x;
    v[i]
}

pub fn reborrow(v: &mut Vec<u32>, i: usize, x: u32) -> u32 {
    let r = &mut v[i];
    let alias = &mut *r;
    *alias = x;
    *r
}

pub fn through_helper<T>(v: &Vec<Option<Box<T>>>, i: usize) -> bool {
    let r = &v[i];
    is_full(r)
}

pub fn is_full<T>(r: &Option<Box<T>>) -> bool {
    match r {
        Some(_) => true,
        None => false,
    }
}

pub fn shared_then_mut<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> Option<Box<T>> {
    if is_full(&v[i]) {
        let slot = &mut v[i];
        slot.take()
    } else {
        None
    }
}

pub fn exchange<T>(v: &mut Vec<Option<Box<T>>>, i: usize, x: Option<Box<T>>) -> Option<Box<T>> {
    let slot = &mut v[i];
    let previous = slot.take();
    *slot = x;
    previous
}

pub fn held<T>(_p: &mut T, o: &mut Option<u32>) {
    o.take();
}

pub fn write_box(v: &mut Vec<Box<u32>>, i: usize, x: u32) -> u32 {
    let slot = &mut v[i];
    **slot = x;
    **slot
}

pub fn overwrite<T>(v: &mut Vec<Option<Box<T>>>, i: usize, x: Option<Box<T>>) {
    let slot = &mut v[i];
    *slot = x;
}

pub fn retain<T>(v: &mut Vec<T>, i: usize) {
    let _slot = &mut v[i];
}

pub fn get_box<C: Copy>(v: &Vec<Box<C>>, i: usize) -> C {
    let r = &v[i];
    **r
}

pub fn through_box(v: &Vec<Box<u32>>, i: usize) -> u32 {
    let r = &v[i];
    read_box(r)
}

pub fn read_box(r: &Box<u32>) -> u32 {
    **r
}

pub fn pick<C: Copy>(v: &Vec<Option<Box<C>>>, i: usize, fallback: C) -> C {
    let slot = &v[i];
    match slot {
        Some(b) => **b,
        None => fallback,
    }
}

pub fn borrow_any<T>(v: &Vec<T>, i: usize) {
    let r = &v[i];
    look(r);
}

pub fn look<T>(_slot: &T) {}

pub fn replace_with<T>(v: &mut Vec<Option<Box<T>>>, i: usize, value: T) -> Option<Box<T>> {
    replace_slot(&mut v[i], value)
}

pub fn replace_slot<T>(slot: &mut Option<Box<T>>, value: T) -> Option<Box<T>> {
    let previous = slot.take();
    *slot = Some(Box::new(value));
    previous
}

pub fn store_any<T>(v: &mut Vec<T>, i: usize, x: T) {
    store(&mut v[i], x)
}

pub fn store<T>(slot: &mut T, x: T) {
    *slot = x;
}

pub fn inline_read<C: Copy>(v: &Vec<Option<Box<C>>>, i: usize, other: C) -> C {
    if let Some(b) = &v[i] {
        **b
    } else {
        other
    }
}

pub fn update<T>(v: &mut Vec<Option<Box<T>>>, i: usize, x: T) {
    if let Some(b) = &mut v[i] {
        **b = x;
    }
}

pub fn assign(v: &mut Vec<Option<Box<u32>>>, i: usize, x: u32) {
    let slot = &mut v[i];
    if let Some(b) = slot {
        **b = x;
    }
}

pub fn read_cell<C: Copy>(v: &Vec<Vec<C>>, i: usize, j: usize) -> C {
    let row = &v[i];
    let slot = &row[j];
    *slot
}

pub fn edit_cell<C: Copy>(v: &mut Vec<Vec<C>>, i: usize, j: usize, x: C, change: bool) {
    let row = &mut v[i];
    let item = &mut row[j];
    if change {
        *item = x;
    }
}

pub fn pair<T>(v: &mut Vec<Option<Box<T>>>, i: usize, j: usize) -> Option<Box<T>> {
    let a = &v[i];
    let b = &v[j];
    if is_full(a) && is_full(b) {
        v[i].take()
    } else {
        None
    }
}

pub fn set_flag(v: &mut Vec<bool>, i: usize, b: bool) {
    let bit = &mut v[i];
    *bit = b;
}

pub fn replace_word(v: &mut Vec<Vec<u64>>, i: usize, j: usize, x: u64) -> u64 {
    let before = &v[i][j];
    let old = *before;
    let cell = &mut v[i][j];
    *cell = x;
    old
}

pub fn replace_copy<C: Copy>(v: &mut Vec<C>, i: usize, b: C) -> C {
    let slot = &v[i];
    let prior = *slot;
    let output = &mut v[i];
    *output = b;
    prior
}

pub fn update_boxed(v: &mut Vec<Option<Box<Box<u32>>>>, i: usize, x: Box<u32>) {
    update(v, i, x)
}

#[derive(Clone, Copy)]
pub struct Marker;

pub fn replace_marker(v: &mut Vec<Option<Box<Marker>>>, i: usize, x: Marker) -> Marker {
    let previous_marker = inline_read(v, i, x);
    update(v, i, x);
    previous_marker
}

pub struct Pair {
    pub left: u32,
    pub right: u32,
}

pub fn read_right(v: &Vec<Option<Box<Pair>>>, i: usize, fallback: u32) -> u32 {
    if let Some(b) = &v[i] {
        b.right
    } else {
        fallback
    }
}

pub fn write_right(v: &mut Vec<Option<Box<Pair>>>, i: usize, x: u32) {
    if let Some(b) = &mut v[i] {
        b.right = x;
    }
}
