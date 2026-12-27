verifying "lp_fieldin.c";
int32 f(int32** a, int32* q) { owns a[0..2]; ensures result == 0 or result == 1; } by { step_until(loop(0).entry); loop { invariant 0 <= n and n <= 2; decreases 2 - n; invariant d == 0 or d == 1; } step_until(function.exit); close(); }
