verifying "eq_keys_two_j_to_1_1.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
resource two(k: int32) { owns box(k); owns box(k); }
void lose(int32 j, int32 k) { requires j == k; consumes two(j); produces box(k); produces box(k); } by { unfold(two(j)); step_until(function.exit); close(); }
