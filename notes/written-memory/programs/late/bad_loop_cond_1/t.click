verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
int32 g(int32* q) { owns box(q); ensures result == result; } by { step_until(loop(0).entry); loop { invariant 0 <= i and i <= 1; decreases 1 - i; } }
