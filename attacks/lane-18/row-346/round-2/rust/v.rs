pub fn set(n: &mut i32) {
    *n = 2;
}
pub fn viacall(n: &mut i32, d: &mut i32) {
    set(n);
}
pub fn branch(n: &mut i32, d: &mut i32, c: bool) {
    if c {
        *n = 2;
    }
}
pub fn reborrow(n: &mut i32, d: &mut i32) {
    let p = &mut *n;
    *p = 2;
}
pub fn twice(n: &mut i32, d: &mut i32) {
    *n = 1;
    *n = 2;
}
