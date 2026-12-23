verifying "t.c";
int32 f(int32 n, int32 c) { requires 0 <= n; ensures at(statement(1).statement(0).entry, i) == result; } by { step_until(loop(0).entry); loop { invariant 0 <= i and i <= n; decreases n - i; } step_until(function.exit); close(); }
