verifying "t.c";
int32 f(int32* p, int32* q, int32 n) { requires 0 <= n; owns *p; requires p == q; requires *p == 0; ensures result == 0; } by { step(); step(); loop { views *p; owns *q; invariant 0 <= i and i <= n; invariant *p == 0; decreases n - i; maintain by { step(); step(); close(); } } step_until(function.exit); close(); }
