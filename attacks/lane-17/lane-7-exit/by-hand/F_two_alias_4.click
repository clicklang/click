verifying "F_two_alias_4.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
void f(struct s* p, int32* a, int32* b, int32* x, int32* y, int32* z) { requires aligned(p, 8); owns buf(p); requires p->d == a; requires p->n == 2; consumes a[2..3]; consumes a[4..6]; consumes b[0..4]; requires x == y; requires y == z; requires z == &b[1]; requires x == b + 1; ensures separate(buf(p), memory(x[0 - 2])); } by { with (buf(p)) { step(); } step_until(function.exit); close(); }
