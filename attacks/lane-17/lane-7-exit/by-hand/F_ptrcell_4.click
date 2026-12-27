verifying "F_ptrcell_4.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
void f(struct s* p, int32* a, int32** k, int32* b) { requires aligned(p, 8); owns buf(p); requires p->d == a; requires p->n == 2; consumes a[2..3]; owns *k; requires *k == b; consumes b[0..3];  ensures separate(buf(p), memory((*k)[0 - 1])); } by { with (buf(p)) { step(); } step(); step_until(function.exit); close(); }
