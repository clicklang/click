verifying "field_nb2_to_2.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
resource nb(k: int32) { field v: int32; owns box(k); fact v == 3; }
resource nb2(k: int32) { field v: int32; owns 2 of box(k); fact v == 3; }
void run() { consumes a: nb2(0); produces 2 of box(0); } by { unfold(a); step_until(function.exit); close(); }
