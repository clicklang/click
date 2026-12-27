verifying "F_int_alias_2.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
void f(struct s* p, int32* a, int32* b, int32 i, int32 n) { requires aligned(p, 8); owns buf(p); requires p->d == a; requires p->n == 2; consumes b[0..5]; requires i == 2; requires n == i; ensures separate(buf(p), memory(p->d[n - 1])); } by { with (buf(p)) { step(); } step_until(function.exit); close(); }
