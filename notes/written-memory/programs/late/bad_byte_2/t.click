verifying "t.c";
resource a(p: uint8*, n: int32) { if n > 0 { owns uninitialized(p[0..n]); } }
int32 g(uint8* q, int32 n) { owns a(q, n); ensures result == result; } by { if n > 0 { unfold(a(q, n)); step_until(function.exit); fold(a(q, n)); close(); } else { step_until(function.exit); close(); } }
