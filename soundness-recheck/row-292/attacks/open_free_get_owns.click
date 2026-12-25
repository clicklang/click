verifying "open_free_get_owns.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
extern void get() { produces box(0); }
void run(int32* p) { consumes blk(p); produces box(0); } by { unfold(blk(p)); step(); step(); step_until(function.exit); close(); }
