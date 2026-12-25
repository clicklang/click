verifying "two_groups_wrapped_both.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
resource tw(k: int32, j: int32) { owns 2 of box(k); }
void lose() { owns tw(0, 1); owns tw(0, 2);  }
