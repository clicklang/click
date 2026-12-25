verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
void init(int32* p) { owns uninitialized(*p); ensures defined(*p); ensures *p == 1; }
int32 g(int32* q) { owns box(q); ensures result == 0 or result == 1; } by { if q == 0 { step_until(function.exit); close(); } else { unfold(box(q)); step_until(function.exit); fold(box(q)); close(); } }
