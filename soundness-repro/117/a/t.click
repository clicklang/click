verifying "lib.rs";
fn div(o: Option<u32>, a: usize, b: usize) -> u32 { requires o == Option<u32>::Some(5u32); ensures result == 5u32; }
