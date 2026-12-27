verifying "loop_inside_with.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
void f(struct s* p, int32* a, int32* b, int32 k) { requires aligned(p, 8); owns buf(p); requires p->d == a; requires p->n == 2; consumes a[2..5]; consumes b[0..4];  ensures 0 == 0; } by { step(); step(); with (buf(p)) { loop { decreases 2 - i; invariant 0 <= i; invariant i <= 2; invariant p->n == 2 + i; invariant p->d == a; } } step_until(function.exit); close(); }
