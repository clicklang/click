verifying "two_memory_only_unpack.c";
resource m(k: int32) { let q: int32* where 0 == 0; owns q[0..1]; }
resource two(k: int32) { owns m(k); owns m(k); }
void lose() { consumes two(0); produces 2 of m(0); } by { unfold(two(0)); step_until(function.exit); close(); }
