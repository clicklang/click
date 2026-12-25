verifying "n_to_m.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
void lose(int32 n, int32 m) { requires 0 <= m and m < n; consumes n of box(0); produces m of box(0); }
