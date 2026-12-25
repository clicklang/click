verifying "f.c";
extern void z(int *p) { owns *p; ensures *p == 0 or *p == old(*p); }
int32 f(int32 n, int32 k, int32* p) {
    requires 1 <= n and n <= 100;
    requires 2 <= k and k <= 2;
    owns p[0..n];
    requires forall (q: int32) { 0 <= q and q < n implies p[q] >= -100 and p[q] <= 100 };
    ensures 0 == 0;
} by {
    step(); step(); step(); step(); step(); step(); 
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        invariant h.p == &s;
        invariant forall (q: int32) { n <= q and q < n implies p[q] != 0 };
        invariant i >= i;
        invariant forall (q: int32) { 0 <= q and q < i implies p[q] == 0 };
        
    }
    step_until(function.exit); close();
}
