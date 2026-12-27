verifying "F_loop_len_4.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
void f(struct s* p, int32* a, int32* b, int32 k) { requires aligned(p, 8); owns *p; owns b[0..4]; requires p->n == 0;  ensures separate(memory(b[p->n..4]), memory(b[2])); } by { step(); step(); loop { decreases 2 - i; invariant 0 <= i; invariant i <= 2; invariant p->n == i; } step_until(function.exit); close(); }
