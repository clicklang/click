verifying "F_view_both_1.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
void f(struct s* p, int32* a, int32* b, int32 i, int32 n) { views b[0..4]; views a[0..4]; ensures separate(memory(a[0..4]), memory(b[0..2])); } by { step(); step_until(function.exit); close(); }
