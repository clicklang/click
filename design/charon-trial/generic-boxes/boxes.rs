pub fn boxed<T: Copy>(x: T) -> Box<T> {
    Box::new(x)
}

pub fn unboxed<T: Copy>(b: Box<T>) -> T {
    *b
}

pub fn round_trip(x: u32) -> u32 {
    unboxed(boxed(x))
}

#[derive(Clone, Copy)]
pub struct Marker;

pub fn marker_trip() {
    let marker = Marker;
    let b = boxed(marker);
    let _m = unboxed(b);
}
