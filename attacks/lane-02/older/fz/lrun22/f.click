verifying "f.c";
int32 f(int32 n, int32 k, int32* p) {
    requires 1 <= n and n <= 20;
    requires -5 <= k and k <= 5;
    owns p[0..n];
    requires forall (q: int32) { 0 <= q and q < n implies p[q] >= -100 and p[q] <= 100 };
    ensures 0 == 0;
} by {
    step(); step(); step(); step(); step(); step(); 
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        
        maintain by { step(); step(); step(); loop { decreases k - j; invariant 0 <= j and (j <= k or k <= 0); invariant 0 <= i and i <= n; } step(); }
    }
    step_until(function.exit); close();
}
