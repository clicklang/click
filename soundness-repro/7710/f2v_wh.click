verifying "t.c";
resource c(h: struct s*) { owns h->d; let q: int32* where h->d == q; owns allocation(q, 4); owns q[0..1]; } extern void es(struct s* h) { consumes c(h); produces h->d; }
int32 f2(struct s* h, int32* y) { requires aligned(h, 8); requires h->d == y; consumes c(h); produces h->d; ensures 0 == 0; }
