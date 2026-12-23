fn ap(f: &dyn Fn(i32) -> i32, x: i32) -> i32 { f(x) }
pub fn c2() -> i32 { let mut k = 5; let s = move |y| y + k; k = 1; let r = ap(&s, 10); if k == 1 { r } else { 0 } }
