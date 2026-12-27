verifying "twolit.c"; resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; } resource top(h: struct s**) { owns *h; owns buf(*h); }
void f(struct s** h, struct s* p, int32* a) { owns top(h); requires *h == p; requires p->n == 2; } by { unfold(top(h)); have *h == p by close(); unfold(buf(p)); step(); fold(buf(p)); fold(top(h)); step_until(function.exit); close(); }
