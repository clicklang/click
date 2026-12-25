extern void z(int *p) { owns *p; ensures *p == 0 or *p == old(*p); }
int32 f(int32 n, int32 k, int32* p) {
    requires 1 <= n and n <= 3;
    requires 0 <= k and k <= 3;
    owns p[0..n];
} by {
    step(); step(); step(); step(); step(); step(); 
    loop {
        invariant 0 <= i and i <= n;
        invariant forall (q: int32) { 0 <= q and q < i implies p[q] == old(p[q]) };
        invariant forall (q: int32) { i <= q and q < n implies p[q] == old(p[q]) };
        invariant p[0] == old(p[0]);
        invariant forall (q: int32) { n <= q and q < n implies p[q] == old(p[q]) };
    }
}