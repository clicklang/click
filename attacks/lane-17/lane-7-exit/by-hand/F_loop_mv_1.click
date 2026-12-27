verifying "F_loop_mv_1.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
void f(struct s* p, int32* a, int32* b, int32 k) { requires aligned(p, 8); owns *p; owns b[0..4]; owns a[0..4];  ensures separate(memory(p->d[0..1]), memory(b[1])); } by { step(); step(); loop { decreases 3 - i; invariant 0 <= i; invariant i <= 3; } step_until(function.exit); close(); }
