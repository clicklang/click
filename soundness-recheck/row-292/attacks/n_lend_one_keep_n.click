verifying "n_lend_one_keep_n.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
void one() { owns box(0); }
void lose(int32 n) { requires n == 2; owns n of box(0); }
