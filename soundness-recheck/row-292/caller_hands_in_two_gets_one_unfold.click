verifying "caller_hands_in_two_gets_one_unfold.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
void put(int32* p) { consumes allocation(p, 4); consumes p[0..1]; produces box(0); } by { fold(blk(p)); fold(box(0)); step_until(function.exit); close(); }
void lose() { consumes 2 of box(0); produces box(0); } by { let { q: x } = unfold(box(0)); fold(box(0)); step_until(function.exit); close(); }
void run(int32* a, int32* b) { consumes allocation(a, 4); consumes a[0..1]; consumes allocation(b, 4); consumes b[0..1]; produces box(0); }
