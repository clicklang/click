verifying "rng.c";
resource span(h: struct s*, b: int32*) { owns *h; owns b[0..h->n]; }
extern void grow(struct s* h, int32* b) { consumes *b; owns span(h, b); ensures h->n == 1; }
int32 f(struct s* h, int32* b) { owns span(h, b); owns *b; requires h->n == 0; ensures result == 0; } by { step(); step(); loop { decreases 1 - i; invariant 0 <= i and i <= 1; } step_until(function.exit); close(); }
