verifying "F_call_or_2.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
extern void mvx(struct s* p, int32* a, int32* b) { owns *p; ensures p->d == a or p->d == b; ensures p->n == 0; }
void f(struct s* p, int32* a, int32* b, int32 i, int32 n) { requires aligned(p, 8); owns buf(p); requires p->d == a; requires p->n == 2; consumes b[0..4];  ensures separate(buf(p), memory(p->n)); } by { with (buf(p)) { step(mvx); } step_until(function.exit); close(); }
