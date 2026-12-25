verifying "two_box_1_lost.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
resource two(k: int32) { owns box(k); owns box(k); }
extern int32* pick() { produces blk(result); }
extern void get() { produces box(0); }
extern void eat(int32* p) { consumes blk(p); }
extern void drop1() { consumes box(0); }
void run(int32* p) { owns two(0); consumes box(1); }
