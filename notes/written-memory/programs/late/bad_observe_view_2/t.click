verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
int32 g(int32* q) { views box(q); ensures result == result; } by { if q == 0 { step_until(function.exit); close(); } else { observe(box(q)); step_until(function.exit);  close(); } }
