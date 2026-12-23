verifying "order.rs";

fn swap(a: u32, b: u32) -> u32 {
    ensures result == a;
}

fn swap_through_a_borrow(a: u32, b: u32) -> u32 {
    ensures result == a;
}

fn take_then_test(n: u32) -> u32 {
    requires n == 7u32;
    ensures result == 7u32;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 2u32 - i;
        invariant i == 0u32;
        invariant held == 7u32;
    }
}
