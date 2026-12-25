verifying "t.c";
resource box(p: uint32*) { if p != 0 { owns uninitialized(p[0..1]); } }
int32 g(uint32* q) { consumes box(q); ensures result == result; } by { if q == 0 { step_until(function.exit); close(); } else { unfold(box(q)); step_until(function.exit);  close(); } }
