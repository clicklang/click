verifying "t.c";
int32 f(int32* p, int32* m, int32 n) {
    owns m[0..1]; owns p[0..1];
    requires n >= 1; requires n <= 5;
    ensures result == 1;
} by {
    step(); step(); step(); step();
    loop { invariant i >= 0 and i <= n; decreases n - i; }
}
