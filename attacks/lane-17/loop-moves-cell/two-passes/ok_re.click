verifying "ok_re.c";
resource buf(h: struct s*) { owns *h; owns h->d[0..1]; }
resource buf2(h: struct s*) { owns *h; owns h->d[0..1]; }
resource cell(p: int32*) { owns *p; }
resource cell2(p: int32*) { owns *p; }
resource out(h: struct s*) { owns buf(h); }
resource sp(h: struct s*, b: int32*) { owns *h; owns b[0..h->n]; }
resource sp2(h: struct s*, b: int32*) { owns *h; owns b[0..h->n]; }
extern void swallow(struct s* h, int32* p) { consumes *p; owns buf(h); ensures h->d == p; }
extern void conv(struct s* h, int32* p) { consumes *p; consumes buf(h); produces buf2(h); ensures h->d == p; }
extern void wrap(struct s* h, int32* p) { consumes *p; consumes buf(h); produces out(h); ensures h->d == p; }
extern void open_(struct s* h, int32* p) { owns *p; consumes buf(h); produces *h; ensures h->d == p; }
extern void re(int32* q) { consumes cell(q); produces cell2(q); }
extern void grow(struct s* h, int32* b) { consumes *b; owns sp(h, b); ensures h->n == 1; }
extern void grow2(struct s* h, int32* b) { consumes *b; consumes sp(h, b); produces sp2(h, b); ensures h->n == 1; }
extern void swallowc(struct s* h, int32* p) { consumes cell(p); owns buf(h); ensures h->d == p; }
extern void keep(struct s* h, int32* p) { owns *p; owns buf(h); }
int32 f(struct s* h, struct s* k, int32* p, int32* q) { requires aligned(h, 8); requires aligned(k, 8); owns buf(h); owns *p; owns cell(q);  ensures 0 == 0; } by { step(); step(); loop { decreases 2 - i; invariant 0 <= i and i <= 2;  maintain by { step(); step(); unfold(cell(q)); fold(cell2(q)); } } step_until(function.exit); close(); }
