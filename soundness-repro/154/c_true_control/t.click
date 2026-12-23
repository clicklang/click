verifying "t.c";
void h(int32* m) { owns m[0..1]; ensures true; } by { step_until(loop(0).entry); loop { owns m[0..1]; invariant 0 <= d and d <= 1; decreases 1 - d; } }
int32 f(int32 n, int32* m) { owns g; owns m[0..1]; ensures result == 1; }
