verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
int32 g(int32* q, int32* z) { owns box(q); views *z; ensures result == result; }
