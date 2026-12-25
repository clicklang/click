verifying "f.c";
int32 f(int32 n, int32 k, int32* p) {
    requires 1 <= n and n <= 20;
    requires -5 <= k and k <= 5;
    owns p[0..n];
    ensures 0 == 0;
} by {
    step(); step(); step(); step(); step(); step(); 
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        invariant i <= i;
        invariant forall (q: int32) { 0 <= q and q < n implies p[q] == old(p[q]) };
        invariant i == i;
        invariant forall (q: int32) { 0 <= q and q < i implies p[q] == old(p[q]) };
        invariant forall (q: int32) { 0 <= q and q < n implies old(p[q]) <= t };
        
    }
    step_until(function.exit); close();
}
