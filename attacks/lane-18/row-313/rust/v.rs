pub fn grow(n: &mut i32, d: &mut i32) {
    *n = 2;
}
pub fn caller(n: &mut i32, d: &mut i32) {
    grow(n, d);
}
pub fn branch(n: &mut i32, d: &mut i32, c: bool) {
    if c {
        *n = 2;
    }
}
pub fn repeat(n: &mut i32, d: &mut i32, k: i32) {
    let mut i = 0;
    while i < k {
        *n = 2;
        i += 1;
    }
}
