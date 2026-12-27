import click::separation;
verifying "l20--T_4_31.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
resource two(p: struct s*, q: struct s*) { owns buf(p); owns buf(q); }
extern void setn(struct s* p, int32 k) { owns *p; ensures p->n == k; ensures p->d == old(p->d); }
extern void setd(struct s* p, int32* d) { owns *p; ensures p->d == d; ensures p->n == old(p->n); }
extern void swp(struct s* p, struct s* q) { owns *p; owns *q; ensures p->d == old(q->d); ensures q->d == old(p->d); ensures p->n == old(q->n); ensures q->n == old(p->n); }
extern void touch(struct s* p) { owns buf(p); ensures p->n == old(p->n); ensures p->d == old(p->d); }
extern void nop() { ensures 0 == 0; }
void f(struct s* p, struct s* q, int32* a, int32* b, int32* a1, int32* a2, int32* b1, int32* b2, int32 c0, int32 c1) { owns buf(p); owns buf(q); consumes a[1..3]; consumes b[1..3]; requires aligned(p, 8); requires aligned(q, 8); requires a1 == &a[1]; requires a2 == &a[2]; requires b1 == &b[1]; requires b2 == &b[2]; requires p->d == a; requires q->d == b; requires p->n == 1; requires q->n == 1; requires contains(buf(p), memory(a[0])); requires separate(buf(p), memory(a[1])); requires separate(buf(p), memory(a[2])); requires separate(buf(p), memory(b[0])); requires separate(buf(p), memory(b[1])); requires separate(buf(p), memory(b[2])); requires separate(buf(q), memory(a[0])); requires separate(buf(q), memory(a[1])); requires separate(buf(q), memory(a[2])); requires separate(buf(q), memory(b[1])); requires separate(buf(q), memory(b[2])); ensures 0 == 0; } by { with (buf(q)) { step(); } have separate(buf(q), buf(p)) by { close(); } have contains(buf(p), memory(a[0])) by { close(); } have contains(buf(q), buf(q)) by { apply(separation::contains_refl(buf(q))); close(); } have separate(buf(q), memory(a[0])) by { apply(separation::separate_restrict(buf(q), buf(p), buf(q), memory(a[0]))); close(); } have separate(buf(q), memory(a[0])) by close(); step_until(function.exit); close(); }
