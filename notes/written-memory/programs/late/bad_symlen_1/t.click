verifying "t.c";
resource a(p: int32*, n: int32) { if p != 0 { owns uninitialized(p[0..n]); } }
int32 g(int32* q, int32 n) { owns a(q, n); ensures result == result; }
