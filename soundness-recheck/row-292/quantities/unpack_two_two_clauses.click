verifying "unpack_two_two_clauses.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
resource two(k: int32) { owns box(k); owns box(k); }
void lose() { consumes two(0); produces box(0); produces box(0); } by { unfold(two(0)); step_until(function.exit); close(); }
