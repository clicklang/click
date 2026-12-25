verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
int32 g(int32* q) { owns box(q); ensures result == 0; } by { if q == 0 { step_until(function.exit); close(); } else { unfold(box(q)); have defined(q[0]) by { close(); } step_until(function.exit); fold(box(q)); close(); } }
