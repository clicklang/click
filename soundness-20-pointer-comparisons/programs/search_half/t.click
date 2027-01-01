verifying "t.c";
int32 f(int32* b, int32 n) { views b[0..n]; requires 0 <= n; ensures result == 0 or result == 1; } by { step(); step(); step(); step(); step(); step(); step(); step(); loop { decreases n - i; invariant 0 <= i and i <= n; maintain by { step(); step(); close(); } } step_until(function.exit); close(); }
