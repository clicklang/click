verifying "two_keys_a_b_unknown.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
void lose(int32 j, int32 k) { consumes 2 of box(j); consumes box(k); produces 2 of box(k); produces box(j); }
