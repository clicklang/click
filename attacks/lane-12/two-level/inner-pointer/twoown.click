verifying "twoown.c"; resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; } resource top(h: struct s**) { owns *h; owns buf(*h); }
void f(struct s** h, struct s* p, int32* a) { owns *h; owns buf(p); requires *h == p; requires p->n == 2; } by { with (buf(p)) { step(); } step_until(function.exit); close(); }
