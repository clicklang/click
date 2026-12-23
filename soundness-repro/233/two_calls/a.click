verifying "a.c";
int32 f(int32 n) { requires 0 <= n; ensures result == 7; } by { step_until(loop(0).entry); loop { decreases n - i; invariant 0 <= i and i <= n; invariant h.p == &x; } step_until(function.exit); close(); }
