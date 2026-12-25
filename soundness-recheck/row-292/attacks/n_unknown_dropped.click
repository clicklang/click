verifying "n_unknown_dropped.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
void run(int32 n) { requires 0 <= n; consumes n of box(0); }
