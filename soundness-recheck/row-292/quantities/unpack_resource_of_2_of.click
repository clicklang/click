verifying "unpack_resource_of_2_of.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
resource tw(k: int32) { owns 2 of box(k); }
void lose() { consumes tw(0); produces 2 of box(0); } by { unfold(tw(0)); step_until(function.exit); close(); }
