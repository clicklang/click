verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
int32 isset(int32* p) { ensures result != 0 implies p != 0; ensures result == 0 implies p == 0; }
int32 g(int32* q) { owns box(q); ensures result == result; }
