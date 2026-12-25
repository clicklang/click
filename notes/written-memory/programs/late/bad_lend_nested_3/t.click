verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
resource nb(p: int32*) { owns box(p); }
int32 h(int32* p) { views *p; ensures result == old(*p); }
int32 g(int32* q) { owns nb(q); ensures result == result; } by { if q == 0 { step_until(function.exit); close(); } else { unfold(nb(q)); step_until(function.exit); fold(box(q)); fold(nb(q)); close(); } }
