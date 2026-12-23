verifying "g.c";
int32 f() { owns g; requires g == 1; ensures result == 1; } by { step_until(loop(0).entry); loop { owns g; invariant g == 1; invariant 0 <= i and i <= 2; decreases 2 - i; } step_until(function.exit); close(); }
