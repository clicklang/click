verifying "t.c";
resource c(h: struct s*) { owns *h; let q: int32* where h->d == q; owns allocation(q, 4); owns q[0..1]; } extern void es(struct s* h) { consumes c(h); produces *h; }
int32 f3(struct s* h) { requires aligned(h, 8); consumes c(h); produces *h; ensures 0 == 0; }
