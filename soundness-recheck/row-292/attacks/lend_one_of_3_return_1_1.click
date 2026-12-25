verifying "lend_one_of_3_return_1_1.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
void one() { owns box(0); }
void lose() { consumes 3 of box(0); produces box(0); produces box(0); }
