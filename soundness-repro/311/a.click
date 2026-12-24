verifying "a.rs";

// Both claims are false: `M<u32>` has 16 bytes, so byte 16 is outside it.
fn a::mg<T>(p: &mut a::M<T>) {
    owns *p;
    ensures (p as (uint8 *))[16] == 1u8;
}

fn a::mu(p: &mut a::M<u32>) {
    owns *p;
    ensures (p as (uint8 *))[16] == 1u8;
}
