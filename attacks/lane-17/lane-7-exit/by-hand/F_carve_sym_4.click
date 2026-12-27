verifying "F_carve_sym_4.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
void f(struct s* p, int32* a, int32* b, int32 i, int32 n) { requires aligned(p, 8); owns buf(p); requires p->d == a; requires p->n == 2; requires 0 <= i; requires i <= 3; consumes b[0..5];  ensures separate(buf(p), memory(b[4])); } by { with (buf(p)) { step(); } step_until(function.exit); close(); }
