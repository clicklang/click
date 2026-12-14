verifying "order.c";
int32 before(uint8* p, uint8* end) {
    requires same_allocation(p, end);
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases to_integer(end - p);
        invariant same_allocation(p, end);
        maintain by { step(); }
    }
    step_until(function.exit);
}
