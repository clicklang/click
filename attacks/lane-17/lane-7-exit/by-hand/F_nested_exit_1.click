verifying "F_nested_exit_1.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
resource outer(q: struct w*) { owns *q; owns buf(q->p); }
abstract resource tok(p: struct s*);
void f(struct w* q, struct s* p, int32* a, int32* b) { requires aligned(p, 8); requires aligned(q, 8); owns outer(q); requires q->p == p; requires p->d == a; requires p->n == 2; consumes a[2..3]; consumes b[0..4]; ensures separate(outer(q), memory(a[2])); } by { with (outer(q)) { with (buf(q->p)) { step(); } step_until(function.exit); close(); } }
