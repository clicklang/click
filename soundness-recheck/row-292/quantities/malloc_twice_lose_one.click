verifying "malloc_twice_lose_one.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
void put(int32* p) { consumes allocation(p, 4); consumes p[0..1]; produces box(0); } by { fold(blk(p)); fold(box(0)); step_until(function.exit); close(); }
void drop() { consumes 2 of box(0); produces box(0); }
int32 main1() { if result == 1 { produces box(0); } ensures 0 == 0; }
