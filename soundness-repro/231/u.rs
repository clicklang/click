#[unsafe(no_mangle)]
pub fn memcpy(d: &mut i32, s: &i32, n: usize) -> usize { let _ = (d, s); n }
pub fn f(y: &[i32; 100]) -> i32 { let x = *y; x[3] }
