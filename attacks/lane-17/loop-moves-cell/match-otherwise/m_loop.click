verifying "m_loop.c";
spec enum Sign { Neg(int32), Pos(int32) }
resource buf(h: struct s*) { owns *h; owns h->d[0..1]; }
resource sg(q: int32*) { field model: Sign; match model { Sign::Neg(v) => { owns *q; fact *q == v; fact v < 0; }, Sign::Pos(v) => { owns *q; fact *q == v; fact v >= 0; }, } }
extern void swallow(struct s* h, int32* p) { consumes *p; owns buf(h); ensures h->d == p; }
int32 f(struct s* h, int32* p, int32* q, int32 n) { requires aligned(h, 8); owns c: sg(q); owns buf(h); owns *p;  ensures 0 == 0; } by { step(); step(); loop { decreases 2 - i; invariant 0 <= i and i <= 2; owns c: sg(q); maintain by { step(); match c.model ensuring { owns c: sg(q); owns buf(h); owns *p; } { Sign::Neg(v) => { step(); } Sign::Pos(v) => { step(); } } } } step_until(function.exit); close(); }
