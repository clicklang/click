verifying "get_one_return_two.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
extern void get() { produces box(0); }
void run() { consumes box(0); produces 2 of box(0); } by { step(); step_until(function.exit); close(); }
