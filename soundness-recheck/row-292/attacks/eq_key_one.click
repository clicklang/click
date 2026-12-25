verifying "eq_key_one.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
void lose(int32 j, int32 k) { requires j == k; consumes box(j); produces box(k); }
