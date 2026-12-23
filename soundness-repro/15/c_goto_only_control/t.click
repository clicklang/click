verifying "t.c";
int32 f(int32 c) {
    ensures result == 2;
} by {
    step(); step();
    loop {
        invariant i >= 0 and i <= 5;
        decreases 10 - i;
    }
    step_until(function.exit);
    close();
}
