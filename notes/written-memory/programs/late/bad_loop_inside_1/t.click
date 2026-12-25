verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
int32 g(int32* q, int32 n) { requires 0 <= n; owns box(q); ensures result == result; } by { step_until(loop(0).entry); loop { invariant 0 <= i and i <= n; decreases n - i; } }
