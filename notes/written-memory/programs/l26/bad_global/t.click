verifying "t.c";
resource box(p: int32*) { owns *p; }
extern void mess() { consumes gv; produces uninitialized(gv); }
int32 h(int32* p) { owns box(p); ensures result == result; } by { unfold(box(p)); step(); fold(box(p)); close(); }
int32 f() { consumes gv; produces uninitialized(gv); ensures result == result; } by { step(); fold(box(&gv)); step_until(function.exit); unfold(box(&gv)); close(); }
