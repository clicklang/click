verifying "consume_2_view_free_3_to_2.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
void lose() { consumes 4 of box(0); produces 2 of box(0);produces box(0); }
