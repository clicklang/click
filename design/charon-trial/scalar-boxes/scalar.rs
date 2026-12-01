pub fn boxed(x: u32) -> u32 {
    let b = Box::new(x);
    *b + 1
}

pub fn written(x: u32) -> u32 {
    let mut b = Box::new(0u32);
    *b = x;
    *b
}

pub fn make(x: u64) -> Box<u64> {
    Box::new(x)
}

pub fn unbox(b: Box<u64>) -> u64 {
    *b
}

pub fn through(x: u64) -> u64 {
    unbox(make(x))
}

pub fn maybe(x: u32, make: bool) -> u32 {
    let o = if make { Some(Box::new(x)) } else { None };
    match o {
        Some(b) => *b,
        None => 0,
    }
}

