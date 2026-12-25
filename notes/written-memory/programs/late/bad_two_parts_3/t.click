verifying "t.c";
resource a(p: int32*) { if p != 0 { owns p[0..1]; owns uninitialized(p[1..2]); } }
int32 h(int32* p) { views p[0..2]; ensures result == old(p[0]); }
int32 g(int32* q) { owns a(q); ensures result == result; } by { if q == 0 { step_until(function.exit); close(); } else {  step_until(function.exit);  close(); } }
