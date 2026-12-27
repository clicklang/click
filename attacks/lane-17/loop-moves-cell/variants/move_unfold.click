verifying "move_unfold.c";
resource buf(h: struct s*) { owns *h; owns h->d[0..1]; }
resource cell(p: int32*) { owns *p; }
resource box(h: struct s*) { owns *h; owns cell(h->d); }
extern void take(int32* p) { consumes *p; }
extern void swallow(struct s* h, int32* p) { consumes *p; owns buf(h); ensures h->d == p; }
int32 f(struct s* h, int32* p, int32* a, int32 n) { requires aligned(h, 8); owns buf(h); owns *p;  ensures 0 == 0; } by { step(); step(); loop { decreases 1 - i; invariant i <= 1;  maintain by { step(); unfold(buf(h)); step(); fold(buf(h)); } } step_until(function.exit); close(); }
