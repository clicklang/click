verifying "F_w_swap.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..1]; }
resource val(p: struct s*) { field v: int32; owns *p; fact p->n == v; }
resource cell(p: int32*) { owns *p; }
resource row(p: int32*) { owns p[0..4]; }
resource top(h: struct s**) { owns *h; owns buf(*h); }
resource wrap(p: struct s*) { owns buf(p); }
extern void take(struct s* p) { consumes buf(p); }
extern void taker(struct s* p) { consumes *p; }
extern void adj(int32* a, int32* b) { requires a + 4 == b; owns a[0..4]; owns b[0..4]; }
extern void same(struct s* p, struct s* q) { requires p == q; owns *p; }
extern void samei(int32* a, int32* b) { requires a == b; owns b[0..4]; }
extern void mv(struct s** h) { owns *h; }
int32 f(struct s** h, struct s** k, struct s* p, struct s* q, int32* a, int32* b, struct two* w, struct mix* m, int32 i) { requires aligned(h, 8); requires aligned(p, 8); requires aligned(q, 8); requires aligned(m, 8); owns *h; owns *k; owns buf(*h); owns buf(*k);  ensures 0 == 0; } by { with (buf(*h)) { with (buf(*k)) { step(); step(); step(); step(); } } step_until(function.exit); close(); }
