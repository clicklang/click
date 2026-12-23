verifying "lib.rs";
fn drop1(a: u32, b: u32) -> u32 { requires b > 0u32; ensures result == 1u32; }
