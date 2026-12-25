verifying "optional_singles_2_to_1_1.c";
resource o0(q: int32*) { if q != 0 { owns allocation(q, 4); owns q[0..1]; } }
resource opt(k: int32) { let q: int32* where 0 == 0; owns o0(q); }
resource two(k: int32) { owns opt(k); owns opt(k); }
void lose() { consumes two(0); produces opt(0); produces opt(0); } by { unfold(two(0)); step_until(function.exit); close(); }
