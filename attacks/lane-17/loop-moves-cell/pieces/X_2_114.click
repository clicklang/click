verifying "X_2_114.c";
resource buf(h: struct s*) { owns *h; owns h->d[0..1]; }
resource cell(p: int32*) { owns *p; }
resource two(p: int32*) { owns p[0..2]; }
resource box(p: int32*) { owns cell(p); owns p[1..2]; }
extern void swallow(struct s* h, int32* p) { consumes *p; owns buf(h); ensures h->d == p; }
extern void reset(struct s* h, int32* p) { requires h->d == p; owns buf(h); produces *p; }
extern void wrap(int32* p) { consumes *p; produces cell(p); }
extern void wrap2(int32* p) { consumes p[0..2]; produces two(p); }
extern void unwrap(int32* p) { consumes cell(p); produces *p; }
extern void unwrap2(int32* p) { consumes two(p); produces p[0..2]; }
extern void mkbox(int32* p) { consumes cell(p); consumes p[1..2]; produces box(p); }
extern void use(int32* p, int32 a, int32 b) { requires 0 <= a and a <= b; owns p[a..b]; }
extern void part(int32* p, int32 n) { requires 0 <= n and n <= 4; consumes p[0..4]; produces p[0..n]; produces p[n..4]; }
extern void take(int32* p) { consumes *p; }
int32 f(struct s* h, int32* p, int32* q, int32 n, int32 m) { requires aligned(h, 8); requires 0 <= n and n < m and m < 4; owns buf(h); owns p[0..4]; ensures 0 == 0; } by { step(); step(); loop { decreases 2 - i; invariant 0 <= i and i <= 2; maintain by { step(); step(); step(); } } step_until(function.exit); close(); }
