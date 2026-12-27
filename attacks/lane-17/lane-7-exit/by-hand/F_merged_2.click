verifying "F_merged_2.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
void f(struct s* p, int32* a, int32* b, int32 i, int32 n) { requires aligned(p, 8); owns buf(p); requires p->d == a; requires p->n == 2; owns b[0..2]; owns b[2..4]; ensures separate(memory(b[0..2]), memory(b[1..3])); } by { with (buf(p)) { step(); } step_until(function.exit); close(); }
