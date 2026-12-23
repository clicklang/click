verifying "lib.rs";
fn pick(o: Option<u32>, a: usize) -> u32 { requires o == Option<u32>::Some(5u32); ensures result == 5u32; }
