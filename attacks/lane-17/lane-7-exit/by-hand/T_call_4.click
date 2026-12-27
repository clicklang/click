verifying "T_call_4.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
extern void mv(struct s* p, int32* b) { requires p->n == 2; owns *p; ensures p->d == b; ensures p->n == 2; }
void f(struct s* p, int32* a, int32* b, int32 i, int32 n) { requires aligned(p, 8); owns buf(p); requires p->d == a; requires p->n == 2; consumes b[0..4];  ensures separate(buf(p), memory(old(p->d)[1])); } by { with (buf(p)) { step(mv); } step_until(function.exit); close(); }
