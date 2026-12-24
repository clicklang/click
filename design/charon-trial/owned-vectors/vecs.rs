pub fn single<T>(x: T) -> Vec<T> {
    let mut v = Vec::new();
    v.push(x);
    v
}

pub fn append<T>(v: &mut Vec<T>, x: T) {
    v.push(x);
}

pub fn remove<T>(v: &mut Vec<T>) -> Option<T> {
    v.pop()
}

pub fn last<T>(v: &mut Vec<T>) -> T {
    v.pop().unwrap()
}

pub fn length<T>(v: &Vec<T>) -> usize {
    v.len()
}

pub fn push_into<T>(mut v: Vec<T>, x: T) -> Vec<T> {
    v.push(x);
    v
}

pub fn round_trip<T>(x: T) -> T {
    let mut v = Vec::new();
    v.push(x);
    v.pop().unwrap()
}

pub fn nested<T>(x: Option<Box<T>>) -> Option<Box<T>> {
    let mut v: Vec<Option<Box<T>>> = Vec::with_capacity(2);
    v.push(x);
    v.push(None);
    let vacant = v.pop().unwrap();
    let first = v.pop();
    let missing = v.pop();
    if let Some(_) = vacant {
        panic!()
    }
    if let Some(_) = missing {
        panic!()
    }
    first.unwrap()
}

pub fn boxed<T>(x: T) -> T {
    let mut v = Vec::new();
    v.push(Some(Box::new(x)));
    let b = v.pop().unwrap().unwrap();
    drop(v);
    *b
}

pub fn pop_match<T>(x: T) -> T {
    let mut v = Vec::new();
    v.push(Some(Box::new(x)));
    match v.pop() {
        Some(Some(b)) => *b,
        _ => panic!(),
    }
}

pub fn owners<T>(x: T, y: T) -> T {
    let mut v = Vec::new();
    v.push(Some(Box::new(x)));
    v.push(Some(Box::new(y)));
    let b = v.pop().unwrap().unwrap();
    drop(v);
    *b
}

pub fn discard<T>(x: Option<Box<T>>) {
    let mut v = Vec::new();
    v.push(x);
}

pub fn scalar(x: u32) -> u32 {
    round_trip(x)
}

pub fn store<T>(x: Option<Box<T>>) -> Vec<Option<Box<T>>> {
    single(x)
}

pub fn pop_wrap(v: &mut Vec<Option<Box<u32>>>) -> Option<Option<Box<u32>>> {
    remove(v)
}

pub fn box_pop<T>(v: &mut Vec<Box<T>>) -> Box<T> {
    v.pop().unwrap()
}

pub fn twice<C: Copy>(x: C) -> usize {
    let mut v = Vec::new();
    v.push(x);
    v.push(x);
    v.len()
}

#[derive(Clone, Copy)]
pub struct Marker;

pub fn marker(x: Marker) -> usize {
    twice(x)
}

pub fn wrap(x: u32) -> u32 {
    *boxed(Box::new(x))
}

pub fn relay<T>(v: Vec<T>) -> Vec<T> {
    round_trip(v)
}

pub fn double_vec<T>(x: Vec<T>) -> Vec<T> {
    let mut v: Vec<Vec<T>> = Vec::new();
    v.push(x);
    v.pop().unwrap()
}

pub fn move_one<T>(from: &mut Vec<Option<Box<T>>>, into: &mut Vec<Option<Box<T>>>) {
    into.push(from.pop().unwrap());
}

pub fn same_contents<T>() -> Vec<Option<Box<T>>> {
    let mut left: Vec<Option<Box<T>>> = Vec::new();
    let mut right: Vec<Option<Box<T>>> = Vec::new();
    left.push(None);
    right.push(None);
    drop(left);
    right
}
