verifying "t.c";
resource box(p: int32*) { if p != 0 { owns p[0..1]; } }
int32 g(int32* q, int32 n) { owns box(q); ensures result == result; }
