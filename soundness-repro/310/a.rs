#[repr(C)]
pub struct P<T: ?Sized> {
    pub v: Box<T>,
    pub n: u64,
}
#[repr(C)]
pub struct O<T: ?Sized> {
    pub v: Option<Box<T>>,
    pub n: u64,
}
pub fn pg<T: ?Sized>(p: &mut P<T>) {
    p.n = 1;
}
pub fn og<T: ?Sized>(p: &mut O<T>) {
    p.n = 1;
}
