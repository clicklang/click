verifying "F_symidx_in_2.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
void f(struct s* p, int32* a, int32* b, int32 i, int32 n) { requires aligned(p, 8); owns buf(p); requires p->d == a; requires p->n == 2; consumes a[2..3]; consumes a[4..6]; consumes b[0..4]; requires 0 <= i; requires i < 4; ensures separate(buf(p), memory(b[i + 1])); } by { with (buf(p)) { step(); } step_until(function.exit); close(); }
