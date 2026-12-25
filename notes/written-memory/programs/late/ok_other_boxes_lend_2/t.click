verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
int32 h(int32* p) { views *p; ensures result == old(*p); }
resource wb(p: int32*) { if p != 0 { owns *p; } }
int32 g(int32* q, int32* z) { owns box(q); owns wb(z); ensures result == result; }
