verifying "eq_two_j_box_k_to_1j_1k.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
resource two(k: int32) { owns box(k); owns box(k); }
void run(int32 j, int32 k) { requires j == k; consumes two(j); consumes two(k); produces 2 of box(k); produces box(j); } by { unfold(two(j)); unfold(two(k)); step_until(function.exit); close(); }
