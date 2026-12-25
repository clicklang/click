verifying "t_plain_refold_samelen.c";
resource vec(p: struct h*, d: int32*) { owns *p; owns d[0..p->len]; }
void f(struct h* p, int32* d, int32* q, int32* z) { owns vec(p, d); owns *q; requires separate(vec(p, d), memory(*z)); ensures separate(vec(p, d), memory(*z)); } by { unfold(vec(p, d)); step(); fold(vec(p, d));step_until(function.exit); close(); }
