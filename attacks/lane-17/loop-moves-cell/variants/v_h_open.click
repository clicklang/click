verifying "v_h_open.c";
resource buf(h: struct s*) { owns *h; owns h->d[0..1]; }
resource cell(p: int32*) { owns *p; }
resource box(h: struct s*) { owns *h; owns cell(h->d); }
extern void eatcell(struct s* h, int32* p) { consumes cell(p); owns box(h); ensures h->d == p; }
extern void eatcellraw(struct s* h, int32* p) { consumes *p; owns box(h); ensures h->d == p; }
extern void eat_other(struct s* h, int32* p) { consumes *p; owns buf(h); }
extern void eat_abs(struct s* h, int32* p) { consumes *p; owns tok(h); }
abstract resource tok(h: struct s*);
extern void take(int32* p) { consumes *p; }
extern void swallow(struct s* h, int32* p) { consumes *p; owns buf(h); ensures h->d == p; }
int32 f(struct s* h, int32* p, int32* a, int32 n) { requires aligned(h, 8); owns buf(h); owns *p;  ensures 0 == 0; } by { step(); step(); loop { decreases 1 - i; invariant i <= 1; invariant h->d != p; } step_until(function.exit); close(); }
