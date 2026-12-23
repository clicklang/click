verifying "t.c";
int32 f(int32 c) {
    ensures result == 2 or result == 1;
} by {
    step(); step();
    loop {
        invariant i >= 0 and i <= 10;
        decreases 10 - i;
    }
}
