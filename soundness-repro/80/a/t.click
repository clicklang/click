verifying "lib.rs";
fn pick(a: &[u8], i: usize) -> u8 { requires i < a.len(); ensures result == a[i]; }
fn f(xs: &[u8], ys: &[u8]) -> u8 { requires xs.len() > 0u64; requires ys.len() > 0u64; ensures result == ys[0]; }
