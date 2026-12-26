verifying "v.c";
resource c(x: int32*) { let q: int32* where q == x; owns allocation(q, 4); owns q[0..1]; } extern void ec(int32* x) { consumes c(x); }
int32 h8(struct s* h, int32* x) { requires aligned(h, 8); owns *h; consumes c(x); ensures 0 == 0; }
