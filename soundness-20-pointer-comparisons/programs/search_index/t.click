verifying "t.c";
int32 f(int32* b, int32 n, int32* q) { views b[0..n]; requires 0 <= n; ensures result == 0 or result == 1; } by { step(); step(); step(); step(); loop { decreases n - i; invariant 0 <= i and i <= n; invariant r == 0 or r == 1; } step_until(function.exit); close(); }
