verifying "n_get_to_n_1.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
extern void get() { produces box(0); }
void run(int32 n) { requires 0 <= n; requires n < 100; consumes n of box(0); produces (n + 1) of box(0); }
