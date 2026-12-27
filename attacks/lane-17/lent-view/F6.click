verifying "a.c"; resource buf(p: int32*) { owns p[0..2]; }
resource eqd(p: int32*) { owns p[0..2]; fact p[0] == p[1]; }
extern int32 rd(const int32* p) { views p[0..1]; ensures result == p[0]; }
extern int32 two(int32* p, const int32* q) { owns p[0..1]; views q[0..1]; ensures q[0] == old(q[0]); ensures p[0] == 7; }
extern int32 take(int32* p, const int32* q) { owns buf(p); views q[0..1]; ensures q[0] == old(q[0]); }
extern int32 both(const int32* p, const int32* q) { views buf(p); views q[0..1]; ensures result == q[0]; }
extern void done(int32* p) { owns buf(p); }
int32 c6(int32* p) { owns buf(p); ensures result == 2; } by { with (buf(p)) { step(); } step();  step_until(function.exit); close(); }
