verifying "lp_maint_if.c";
resource buf(h: struct s*) { owns *h; owns h->d[0..1]; }
resource cell(p: int32*) { owns *p; }
extern void swallow(struct s* h, int32* p) { consumes *p; owns buf(h); ensures h->d == p; }
extern void take(int32* p) { consumes *p; }
extern int32 test(struct s* h, int32* p) { consumes *p; owns buf(h); ensures h->d == p; }
int32 f(struct s* h, int32* p, struct s* k, int32 n) { requires aligned(h, 8); requires aligned(k, 8); owns buf(h); owns *p;  ensures 0 == 0; } by { step(); step(); loop { decreases 2 - i; invariant i <= 2; maintain by { step(); if n == 0 ensuring { owns buf(h); owns *p; } then { step(); } else { step(); } } } step_until(function.exit); close(); }
