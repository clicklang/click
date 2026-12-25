verifying "t.c";
resource a(p: int32*, n: int32) { if n > 0 { owns uninitialized(p[0..n]); } }
int32 g(int32* q, int32 n) { requires 0 <= n; requires q != 0; owns uninitialized(q[0..1]); ensures result == result; }
