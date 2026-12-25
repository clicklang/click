verifying "guard_both_ways_right.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
extern void get() { produces box(0); }
int32 run(int32 c) { if result == 1 { produces box(0); } if result == 2 { produces 2 of box(0); } }
