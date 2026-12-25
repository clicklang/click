verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
resource n1(p: int32*) { owns box(p); }
resource n2(p: int32*) { owns n1(p); }
int32 g(int32* q) { owns n2(q); ensures result == result; }
