verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
resource nb(p: int32*) { if p != 0 { owns box(p); } }
int32 g(int32* q) { owns nb(q); ensures result == result; }
