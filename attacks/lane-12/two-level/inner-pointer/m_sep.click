verifying "m_sep.c"; resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
void f(struct s* p, int32* a) { owns buf(p); consumes a[2..3]; requires p->d == a; requires p->n == 2; } by { with (buf(p)) { step(); } step_until(function.exit); close(); }
