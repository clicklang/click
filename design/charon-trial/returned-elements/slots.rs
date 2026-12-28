pub fn element<T>(v: &Vec<T>, i: usize) -> &T {
    &v[i]
}

pub fn element_mut<T>(v: &mut Vec<T>, i: usize) -> &mut T {
    &mut v[i]
}

pub fn take<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> Option<Box<T>> {
    element_mut(v, i).take()
}

pub fn occupied<T>(v: &Vec<Option<Box<T>>>, i: usize) -> bool {
    match element(v, i) {
        Some(_) => true,
        None => false,
    }
}

pub fn slot<T>(backing: &Vec<Option<Box<T>>>, n: usize) -> &Option<Box<T>> {
    let values = backing;
    let index = n;
    let item = &values[index];
    item
}

pub fn slot_mut<T>(items: &mut Vec<Option<Box<T>>>, n: usize) -> &mut Option<Box<T>> {
    let values = &mut *items;
    let index = n;
    let item = &mut values[index];
    &mut *item
}

pub fn forward<T>(v: &Vec<Option<Box<T>>>, i: usize) -> &Option<Box<T>> {
    element(v, i)
}

pub fn forward_mut<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> &mut Option<Box<T>> {
    let r = element_mut(v, i);
    &mut *r
}

pub fn take_if_full<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> Option<Box<T>> {
    if let Some(_) = forward(v, i) {
        forward_mut(v, i).take()
    } else {
        None
    }
}

pub fn read<C: Copy>(v: &Vec<Option<Box<C>>>, i: usize, other: C) -> C {
    if let Some(b) = slot(v, i) {
        **b
    } else {
        other
    }
}

pub fn update<T>(v: &mut Vec<Option<Box<T>>>, i: usize, x: T) {
    if let Some(b) = slot_mut(v, i) {
        **b = x;
    }
}

pub fn snapshot(v: &mut Vec<u32>, mut i: usize, j: usize, x: u32) -> u32 {
    let r = element_mut(v, i);
    i = j;
    *r = x;
    *element(v, i)
}

pub fn dual(v: &Vec<u32>, i: usize, j: usize) -> bool {
    let a = element(v, i);
    let b = element(v, j);
    *a == *b
}

pub fn bypass(v: &mut Vec<u32>, i: usize, flag: bool) -> u32 {
    let slot = element_mut(v, i);
    if flag {
        *slot = 7;
    } else {
        v[i] = 3;
    }
    v[i]
}

pub fn edit_cell<C: Copy>(v: &mut Vec<Vec<C>>, i: usize, j: usize, x: C, change: bool) {
    let row = element_mut(v, i);
    let item = element_mut(row, j);
    if change {
        *item = x;
    }
}

pub fn read_cell<C: Copy>(v: &Vec<Vec<C>>, i: usize, j: usize) -> C {
    *element(element(v, i), j)
}

pub fn flag(v: &Vec<bool>, i: usize) -> bool {
    *element(v, i)
}

pub fn extract<T>(x: T) -> T {
    let mut v = Vec::new();
    v.push(Some(Box::new(x)));
    let slot = forward_mut(&mut v, 0);
    let value = slot.take().unwrap();
    v.push(None);
    drop(v);
    *value
}

pub fn touch(v: &mut Vec<Box<u32>>, i: usize) -> &mut Box<u32> {
    let r = &mut v[i];
    **r = 7;
    r
}

pub fn changed() -> u32 {
    let mut v = Vec::new();
    v.push(Box::new(3));
    let ptr = touch(&mut v, 0);
    **ptr
}

pub fn first<T>(v: &Vec<T>) -> &T {
    &v[0]
}

pub fn at_mut<T>(index: usize, values: &mut Vec<T>) -> &mut T {
    &mut values[index]
}

pub fn first_mut<T>(v: &mut Vec<T>) -> &mut T {
    at_mut(0, v)
}

pub fn replace_first(v: &mut Vec<u32>, x: u32) -> u32 {
    let previous = *first(v);
    *first_mut(v) = x;
    previous
}

pub fn inspect<T>(v: &mut Vec<T>, i: usize) -> &T {
    &v[i]
}

pub fn inspect_then_write(v: &mut Vec<u32>, i: usize, x: u32) -> u32 {
    let previous = *inspect(v, i);
    *at_mut(i, v) = x;
    previous
}

pub fn second<'a, T>(_a: &'a Vec<T>, b: &'a Vec<T>, i: usize) -> &'a T {
    &b[i]
}

pub fn second_read(a: &Vec<u32>, b: &Vec<u32>, i: usize) -> u32 {
    *second(a, b, i)
}

pub fn choose_mut<'a, T>(_left: &'a mut Vec<T>, right: &'a mut Vec<T>, i: usize) -> &'a mut T {
    &mut right[i]
}

pub fn update_right(a: &mut Vec<u32>, b: &mut Vec<u32>, i: usize, x: u32) -> u32 {
    let previous = *element(b, i);
    *choose_mut(a, b, i) = x;
    previous
}

pub fn set(v: &mut Vec<u32>, i: usize, x: u32) -> &mut u32 {
    let elt = element_mut(v, i);
    *elt = x;
    elt
}

pub fn set_again(v: &mut Vec<u32>, i: usize, x: u32) -> u32 {
    let previous = *set(v, i, x);
    *element_mut(v, i) = 42;
    previous
}

// The caller can pass a computed index. Write back to that same slot.
pub fn take_next(v: &mut Vec<Option<Box<u32>>>, i: usize) -> Option<Box<u32>> {
    let j = i + 1;
    slot_mut(v, j).take()
}
