verifying "t.c";
resource Raw(p: int32*) { owns uninitialized(p[0..1]); }
extern void hr(int32* p) { owns Raw(p); }
void mm(int32* p) { owns uninitialized(p[0..1]); } by { fold(Raw(p)); step(); unfold(Raw(p)); step_until(function.exit); close(); }
int32 f() { ensures result == 0; }
