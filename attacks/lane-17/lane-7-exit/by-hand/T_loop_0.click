verifying "T_loop_0.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
void f(struct s* p, int32* a, int32* b, int32 k) { requires aligned(p, 8); owns buf(p); requires p->d == a; requires p->n == 2; consumes a[2..3]; consumes b[0..4];  ensures separate(buf(p), memory(b[1])); } by { with (buf(p)) { step(); } step(); step(); loop { decreases 3 - i; invariant 0 <= i; invariant i <= 3; } step_until(function.exit); close(); }
