verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
int32 h(int32* p) { views *p; ensures result == old(*p); }
int32 g(int32* q) { owns box(q); ensures result == result; } by { if q == 0 { step_until(function.exit); close(); } else {  step_until(function.exit);  close(); } }
