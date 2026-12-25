verifying "t_inst_refold_samelen.c";
resource vec(p: struct h*, d: int32*) { field tag: int32; owns *p; owns d[0..p->len]; }
void f(struct h* p, int32* d, int32* q, int32* z) { owns l: vec(p, d); owns *q; requires separate(l, memory(*z)); ensures separate(l, memory(*z)); } by { unfold(l); step(); fold(l);step_until(function.exit); close(); }
