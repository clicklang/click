verifying "wrap_2_to_1.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
resource wrap(k: int32) { owns box(k); }
void lose() { consumes 2 of wrap(0); produces wrap(0); }
