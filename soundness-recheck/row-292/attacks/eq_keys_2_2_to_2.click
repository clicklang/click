verifying "eq_keys_2_2_to_2.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
resource tw(k: int32, j: int32) { owns 2 of box(k); }
void lose(int32 j, int32 k) { requires j == k; consumes tw(j, 1); consumes tw(j, 2); produces 2 of box(k); } by { unfold(tw(j, 1)); unfold(tw(j, 2)); step_until(function.exit); close(); }
