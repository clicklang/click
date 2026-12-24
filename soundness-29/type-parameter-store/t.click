verifying "a.rs";
fn u::t<T: Copy>(a: &mut T, v: T) { owns *a; requires 8u64 < sizeof(T); ensures *a == v; ensures (a as (uint8 *))[8] == old((a as (uint8 *))[8]); }
fn u::w() -> u8 { ensures result == 1u8; }
