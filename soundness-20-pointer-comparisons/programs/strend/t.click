verifying "t.c";
int32 f(uint8 const* s, int32 n) { views s[0..n]; requires 0 <= n; ensures result == 0 or result == 1; } by { step(); step(); step(); step(); loop { decreases n - i; invariant 0 <= i and i <= n; } step_until(function.exit); close(); }
