verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
resource wb(p: int32*) { if p != 0 { owns *p; } }
int32 g(int32* q, int32* z) { owns box(q); owns wb(z); ensures result == result; } by { if z == 0 { step_until(function.exit); close(); } else { if q == 0 { step(); step(); step_until(function.exit); close(); } else { unfold(wb(z)); unfold(box(q)); step_until(function.exit); fold(wb(z)); fold(box(q)); close(); } } }
