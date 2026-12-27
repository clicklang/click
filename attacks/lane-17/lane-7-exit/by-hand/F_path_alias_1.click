verifying "F_path_alias_1.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
void f(struct s* p, int32* a, int32* b, int32* x, int32 c) { requires aligned(p, 8); owns buf(p); requires p->d == a; requires p->n == 2; consumes a[2..3]; consumes a[4..6]; consumes b[0..4]; requires c == 1 implies x == &a[2]; requires c != 1 implies x == &b[1]; ensures separate(buf(p), memory(x[0..2])); } by { branch { true => { with (buf(p)) { step(); } } false => { } } step_until(function.exit); close(); }
