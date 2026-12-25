verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
void hide(int32* p) { requires p != 0; consumes uninitialized(p[0..1]); produces box(p); }
int32 get(int32* p) { owns box(p); ensures p != 0 implies result == old(p[0]); ensures p != 0 implies p[0] == old(p[0]); }
int32 f() { ensures result == 1; } by { step(); step(); step(); step(); step(); step(); step();  unfold(box(&x)); step_until(function.exit); close(); }
