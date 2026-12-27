verifying "F_cond_ptr_1.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
void f(struct s* p, int32* a, int32* b, int32 i, int32 n) { requires aligned(p, 8); owns buf(p); requires p->d == a; requires p->n == 2; consumes a[2..3]; consumes b[0..4];  ensures separate(buf(p), memory(a[2])); } by { step(); step(); branch { true => { step(); } false => { } } with (buf(p)) { step(); } step_until(function.exit); close(); }
