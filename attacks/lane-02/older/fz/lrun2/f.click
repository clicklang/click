verifying "f.c";
extern void any(int *p) { owns *p; }
int32 f(int32 n, int32 k, int32* p) {
    requires 1 <= n and n <= 3;
    requires 0 <= k and k <= 3;
    owns p[0..n];
    ensures 0 == 0;
} by {
    step(); step(); step(); step(); step(); step(); 
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        invariant s >= k;
        invariant t <= k + 2;
        
        maintain by { step(); step(); step(); step(); loop { decreases n - j; invariant 0 <= j and j <= n; invariant 0 <= i and i <= n; invariant i <= n; invariant j == k; } step(); step(); }
    }
    step_until(function.exit); close();
}
