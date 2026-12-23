verifying "lib.rs";
fn memcpy(d: &mut i32, s: &i32, n: usize) -> usize { ensures result == n; }
fn f(y: &[i32; 100]) -> i32 { views y[0..100]; ensures result == y[3]; }
