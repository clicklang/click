fn ap(f: &dyn Fn(i32) -> i32, x: i32) -> i32 { f(x) }
pub fn c2() -> i32 { let k = 1; let s = move |y| y + k; let r = ap(&s, 10); r }
