verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
resource wb(p: int32*) { if p != 0 { owns *p; } }
int32 h(int32* p) { owns wb(p); ensures result == result; } by { if p == 0 { step_until(function.exit); close(); } else { unfold(wb(p)); step_until(function.exit); fold(wb(p)); close(); } }
int32 g(int32* q) { owns box(q); ensures result == result; } by { if q == 0 { unfold(box(q)); fold(wb(q)); step_until(function.exit); unfold(wb(q)); fold(box(q)); close(); } else { unfold(box(q)); fold(wb(q)); step_until(function.exit); unfold(wb(q)); fold(box(q)); close(); } }
