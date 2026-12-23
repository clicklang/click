verifying "c.c";
extern int32* same(int32* p) { ensures result == p; }
int32 f() { ensures result == 7 or result == 1; } by { step_until(loop(0).entry); loop { owns a[0..1]; invariant a[0] == 1 or a[0] == 7; invariant 0 <= i and i <= 2; decreases 2 - i; } step_until(function.exit); close(); }
