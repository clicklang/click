verifying "f.c";

uint32 f(uint32 y) {
    requires y <= 2u32;
    ensures result <= 100u32;
} by {
    step_until(function.exit);
    deduce(y <= 2u32);
}
