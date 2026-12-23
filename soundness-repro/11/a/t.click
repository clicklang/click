verifying "lib.rs";
fn stale(n: u32) -> u32 {
    requires n == 7u32;
    ensures result == 0u32;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 2u32 - i;
        invariant i <= 1u32;
        invariant i == 0u32 implies b == 7u32;
        invariant i == 1u32 implies b == 0u32;
    }
}
