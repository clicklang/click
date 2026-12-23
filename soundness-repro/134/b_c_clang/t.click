verifying "t.c";
int32 f(int32 n) diverges {
    requires n == 1;
    ensures result == 4;
} by {
    step_until(loop(0).entry);
    loop diverges { invariant i == 1; }
}
