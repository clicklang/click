verifying "t.c";
int32 f(int32 c) { ensures result == 2; } by {
    step_until(loop(0).entry);
    loop { invariant i == 0 or i == 10; decreases 10 - i; }
}
