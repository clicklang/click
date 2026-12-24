pub fn full<T>(x: T) -> Option<Box<T>> {
    Some(Box::new(x))
}

pub fn empty<T>() -> Option<Box<T>> {
    None
}

pub fn discard<T>(slot: Option<Box<T>>) {
    let _ = slot;
}

pub fn dispose<T>(slot: Option<Box<T>>) {
    drop(slot)
}

pub fn take<T>(slot: &mut Option<Box<T>>) -> Option<Box<T>> {
    slot.take()
}

pub fn round_trip<T>(x: T) -> T {
    let mut slot = full(x);
    let first = take(&mut slot);
    let second = take(&mut slot);
    if let Some(_) = second { panic!() }
    match first {
        Some(b) => *b,
        None => panic!(),
    }
}

pub fn nested(x: u32) -> u32 {
    *round_trip(Box::new(x))
}

pub fn forward<U>(slot: Option<U>) -> Option<U> {
    slot
}

pub fn pass<T>(slot: Option<Box<T>>) -> Option<Box<T>> {
    forward(slot)
}

pub fn scalar(slot: Option<u32>) -> Option<u32> {
    forward(slot)
}

pub fn extract<T>(slot: Option<Box<T>>) -> Box<T> {
    slot.unwrap()
}

pub fn direct<T>(value: T) -> T {
    *Some(Box::new(value)).unwrap()
}

pub fn or_default<T>(slot: Option<Box<T>>, fallback: Box<T>) -> Box<T> {
    slot.unwrap_or(fallback)
}

pub fn clear(x: u32) -> Option<Box<u32>> {
    discard(pass(full(x)));
    pass(empty::<u32>())
}

#[derive(Clone, Copy)]
pub struct Marker;

pub fn marker_trip() {
    let marker = Marker;
    let _back = round_trip(marker);
}

pub fn extract_ok<T>(input: Result<T, u32>) -> T {
    input.unwrap()
}

pub fn drop_result<T>(input: Result<Box<T>, u32>) {
    let _ = input;
}

pub struct Wrap<T> {
    value: T,
}

pub fn owner_trip(x: u32) -> u32 {
    let wrapped = Wrap { value: Box::new(x) };
    let out = round_trip(wrapped);
    *out.value
}

pub fn unbox_some<T>(slot: Option<Box<T>>) -> Option<T> {
    match slot {
        Some(b) => Some(*b),
        None => None,
    }
}

pub fn box_some<T>(slot: Option<T>) -> Option<Box<T>> {
    match slot {
        Some(x) => Some(Box::new(x)),
        None => None,
    }
}
