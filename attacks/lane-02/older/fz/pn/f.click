verifying "f.c";
int32 f(int32 n, int32 k, int32* p) {
    requires 1 <= n and n <= 100;
    owns p[0..n];
} by {
    step(); step(); step(); step(); step(); step(); 
    loop {
        decreases i;
        invariant 0 <= i and i <= n;
        invariant s <= t;
        invariant forall (q: int32) { 0 <= q and q < i implies p[q] == old(p[q]) };
        invariant forall (q: int32) { n <= q and q < n implies p[q] == old(p[q]) };
        invariant forall (q: int32) { i <= q and q < n implies p[q] == q + 1 };
        
    }
    step_until(function.exit); close();
}
