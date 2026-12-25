verifying "open_own_get_one_owns_box.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
extern void get() { produces box(0); }
void run() { owns box(0); } by { let { q: x } = unfold(box(0)); step(); step_until(function.exit); close(); }
