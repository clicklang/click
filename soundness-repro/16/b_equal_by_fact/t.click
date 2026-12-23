verifying "t.c";
int32* id(int32* p) { ensures result == p; }
int32 f(int32 n) {
    requires n >= 1; requires n <= 5;
    ensures result == 1;
} by {
    step_until(loop(0).entry);
    loop { invariant i >= 0 and i <= n; decreases n - i; }
    step_until(function.exit);
    close();
}
