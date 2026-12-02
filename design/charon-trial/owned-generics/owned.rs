pub fn boxed<T>(x: T) -> Box<T> {
    Box::new(x)
}

pub fn boxed_word(x: u32) -> u32 {
    let b = boxed(x);
    *b
}
