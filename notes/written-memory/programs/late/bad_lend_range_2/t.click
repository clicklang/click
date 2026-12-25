verifying "t.c";
resource a(p: int32*, n: int32) { if n > 0 { owns uninitialized(p[0..n]); } }
int32 h(int32* p, int32 n) { requires n > 0; views p[0..n]; ensures result == old(p[0]); }
int32 g(int32* q, int32 n) { owns a(q, n); ensures result == result; }
