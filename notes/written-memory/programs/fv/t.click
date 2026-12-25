verifying "t.c";
resource box(p: int32*) { owns *p; }
int32 get(int32* p) { owns box(p); ensures result == old(*p); ensures *p == old(*p); } by { unfold(box(p)); step(); fold(box(p)); close(); }
int32 f() { ensures result == 1; } by { step(); step(); step(); fold(box(&x)); step(); step(); step(); step(); unfold(box(&x)); step_until(function.exit); close(); }
