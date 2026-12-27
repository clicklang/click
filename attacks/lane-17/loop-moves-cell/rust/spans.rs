pub fn grow(h: &mut i32, b: &mut i32) { *h = 1; *b = 7; }

pub fn f(h: &mut i32, b: &mut i32) -> i32 {
    let mut i: i32 = 0;
    while i < 1 {
        i = i + 1;
        grow(h, b);
    }
    0
}

pub fn g(h: &mut i32, b: &mut i32) -> i32 {
    grow(h, b);
    0
}
