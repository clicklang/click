verifying "swap_body_lose_x.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
void run(int32* p) { owns box(0); consumes blk(p); } by { let { q: x } = unfold(box(0)); fold(box(0)); step_until(function.exit); close(); }
