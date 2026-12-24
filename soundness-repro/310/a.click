verifying "a.rs";

// Both claims are false at T = [u32], where the box takes 16 bytes.
fn a::pg<T>(p: &mut a::P<T>) {
    owns *p;
    ensures (p as (uint64 *))[1] == 1u64;
}

fn a::og<T>(p: &mut a::O<T>) {
    owns *p;
    ensures (p as (uint64 *))[1] == 1u64;
}
