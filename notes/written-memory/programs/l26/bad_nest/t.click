verifying "t.c";
resource box(p: int32*) { owns *p; }
resource bb(p: int32*) { owns box(p); }
int32 h(int32* p) { owns bb(p); ensures result == result; } by { unfold(bb(p)); unfold(box(p)); step(); fold(box(p)); fold(bb(p)); close(); }
int32 f(int32* x) { owns uninitialized(*x); ensures result == result; } by { fold(box(x)); fold(bb(x)); step_until(function.exit); unfold(bb(x)); unfold(box(x)); close(); }
