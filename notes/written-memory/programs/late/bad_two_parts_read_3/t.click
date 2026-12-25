verifying "t.c";
resource a(p: int32*) { if p != 0 { owns p[0..1]; owns uninitialized(p[1..2]); } }
int32 g(int32* q) { owns a(q); ensures result == result; } by { if q == 0 { step_until(function.exit); close(); } else { unfold(a(q)); step_until(function.exit); fold(a(q)); close(); } }
