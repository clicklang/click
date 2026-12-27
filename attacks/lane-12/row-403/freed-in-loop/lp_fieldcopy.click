verifying "lp_fieldcopy.c";
int32 f(int32** a, int32* q) { owns a[0..2]; ensures result == 0 or result == 1; } by { step_until(loop(0).entry); loop { invariant 0 <= n and n <= 2; decreases 2 - n;  } step_until(function.exit); close(); }
