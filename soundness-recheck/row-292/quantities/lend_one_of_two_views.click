verifying "lend_one_of_two_views.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
void one() { views box(0); }
void lose() { owns 2 of box(0); }
