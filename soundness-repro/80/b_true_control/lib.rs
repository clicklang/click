fn pick(a: &[u8], i: usize) -> u8 { a[i] }
pub fn f(xs: &[u8], ys: &[u8]) -> u8 { let mut s = xs; pick(&*s, { s = ys; 0 }) }
