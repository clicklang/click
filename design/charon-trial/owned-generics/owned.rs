pub fn boxed<T>(x: T) -> Box<T> {
    Box::new(x)
}

pub fn boxed_word(x: u32) -> u32 {
    let b = boxed(x);
    *b
}

pub fn unboxed<T>(b: Box<T>) -> T {
    *b
}

pub fn unboxed_word(x: u32) -> u32 {
    unboxed(boxed(x))
}

pub fn drop_nested(x: u32) -> u32 {
    let b = boxed(Box::new(x));
    **b
}

pub fn unwrap_nested(b: Box<Box<u32>>) -> Box<u32> {
    *b
}

pub fn wrap(b: Box<u32>) -> Box<Box<u32>> {
    boxed(b)
}
