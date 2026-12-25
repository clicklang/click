verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
resource wb(p: int32*) { if p != 0 { owns *p; } }
int32 g(int32* q) { consumes box(q); if q != 0 { produces wb(q); } ensures result == result; } by { if q == 0 { step_until(function.exit); close(); } else { unfold(box(q)); step_until(function.exit); fold(wb(q)); close(); } }
