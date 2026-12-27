verifying "F_self_8.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
void f(struct s* p, int32* a, int32* b, int32 i, int32 n) { requires aligned(p, 8); owns buf(p); requires p->d == a; requires p->n == 2; consumes a[2..3]; owns b[0..4]; owns a[4..8]; requires 0 <= n; requires n <= 4; requires 0 <= i; requires i < 4; ensures separate(memory(a[4..8]), memory(a[5..6])); } by { with (buf(p)) { step(); } step_until(function.exit); close(); }
