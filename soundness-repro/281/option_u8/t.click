verifying "a.rs";
fn u::t(p: &Option<u8>) -> i32 { views *p; ensures address(p + 1) == address(p) + 8u64; }
