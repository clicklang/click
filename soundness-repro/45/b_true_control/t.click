verifying "t.c";
int32 f(int32* m, int32 n) {
    owns m[0..1];
    requires n >= 1; requires n <= 5;
    ensures result == 1;
} by {
    step(); step(); step(); step();
    branch ensuring { fact 1 == 1; } { true => { step(); close(); } false => { } }
    step(); step();
    loop { invariant i >= 0 and i <= n; decreases n - i; }
}
