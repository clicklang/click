verifying "f.c";
int32 f(int32 n, int32 k, int32* p) {
    requires 1 <= n and n <= 3;
    requires 2 <= k and k <= 2;
    owns p[0..n];
    requires forall (q: int32) { 0 <= q and q < n implies p[q] >= -100 and p[q] <= 100 };
    ensures forall (q: int32) { 0 <= q and q < n implies p[q] == q };
} by {
    step(); step(); step(); step(); step(); step(); 
    loop {
        decreases i;
        invariant 0 <= i and i <= n;
        
    }
    step_until(function.exit); close();
}
