verifying "F_field_grow_3.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
void f(struct s* p, int32* a, struct t* t) { requires aligned(p, 8); owns buf(p); requires p->d == a; requires p->n == 2; consumes a[2..3]; consumes *t;  ensures separate(buf(p), memory(t[1].a)); } by { with (buf(p)) { step(); } step_until(function.exit); close(); }
