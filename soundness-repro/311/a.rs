pub struct M<T> {
    pub a: u8,
    pub b: Box<T>,
    pub c: u8,
}
pub fn mg<T>(p: &mut M<T>) {
    p.c = 1;
}
pub fn mu(p: &mut M<u32>) {
    mg(p);
}
