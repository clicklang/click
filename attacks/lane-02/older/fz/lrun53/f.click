verifying "f.c";
extern void a(int *p) { owns *p; requires *p < 1000000; ensures *p == old(*p) + 1; }
extern int g(int x) { ensures result == x; }
int32 f(int32 n, int32 k, int32* p) {
    requires 1 <= n and n <= 3;
    requires 0 <= k and k <= 3;
    owns p[0..n];
    requires forall (q: int32) { 0 <= q and q < n implies p[q] >= -100 and p[q] <= 100 };
    ensures 0 == 0;
} by {
    step(); step(); step(); step(); step(); step(); 
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        invariant forall (q: int32) { i <= q and q < n implies p[q] == old(p[q]) };
        invariant forall (q: int32) { n <= q and q < n implies p[q] <= q };
        
        maintain by { step(); step(); step(); step(); step(); loop { decreases i - j; invariant 0 <= j and (j <= i or i <= 0); invariant 0 <= i and i <= n; invariant forall (q: int32) { 0 <= q and q < j implies p[q] >= q }; } step(); step(); }
    }
    step_until(function.exit); close();
}
