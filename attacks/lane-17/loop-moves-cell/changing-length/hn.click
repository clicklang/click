verifying "hn.c";
resource sp(h: struct s*) { owns *h; owns h->d[0..h->n]; }
resource arr(p: int32*, n: int32) { owns p[0..n]; }
extern void tk(int32* p, int32 n) { requires 0 <= n; consumes p[0..n]; }
extern void tk1(int32* p) { consumes *p; }
extern void put(struct s* h, int32* p, int32 n) { requires 0 <= n; consumes p[0..n]; owns *h; ensures h->n == old(h->n); ensures h->d == old(h->d); }
extern void keep(int32* p, int32 n) { requires 0 <= n; owns p[0..n]; }
int32 f(struct s* h, int32* p, int32 n) { requires aligned(h, 8); requires 1 <= n and n <= 5; owns *h; owns h->d[0..h->n]; requires 1 <= h->n and h->n <= 5;  ensures 0 == 0; } by { step(); step(); loop { decreases 2 - i; invariant 0 <= i and i <= 2; invariant 0 <= h->n and h->n <= 5; } step_until(function.exit); close(); }
