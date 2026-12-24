pub fn g<T>(x: T, y: &mut u32) -> T { *y = 0; x }
pub fn f() -> u32 { let mut b = Box::new(5u32); let r = g(Box::new(1u32), &mut b); *b }
