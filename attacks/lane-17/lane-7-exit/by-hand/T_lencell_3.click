verifying "T_lencell_3.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
void f(struct s* p, int32* a, int32* b, int32* k) { requires aligned(p, 8); owns buf(p); requires p->d == a; requires p->n == 2; consumes a[2..3]; owns *k; requires *k == 2; consumes b[0..*k];  ensures separate(buf(p), memory(b[old(*k) - 1])); } by { with (buf(p)) { step(); } step(); step_until(function.exit); close(); }
