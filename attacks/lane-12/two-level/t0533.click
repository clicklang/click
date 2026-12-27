verifying "t0533.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
resource top(h: struct s**, p: struct s*) { owns *h; owns buf(p); }
void f(struct s** h, struct s* p, struct s* q, int32* a, int32* b, int32* a1) { owns top(h, p); requires p->d == a; requires p->n == 2; requires q->d == b; requires q->n == 2; requires a1 == &a[1]; requires separate(top(h, p), memory(a[2])); owns buf(q); owns a[2..3]; owns b[2..3]; produces a[0..1]; produces a[1..2]; ensures separate(top(h, p), memory(a[2])); } by { with (top(h, p)) { with (buf(p)) { step(); } } with (top(h, p)) { with (buf(p)) { step(); } } with (top(h, p)) { with (buf(p)) { step(); } } step_until(function.exit); close(); }
