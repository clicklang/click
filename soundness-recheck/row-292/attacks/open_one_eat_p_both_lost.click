verifying "open_one_eat_p_both_lost.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
extern int32* pick() { produces blk(result); }
extern void get() { produces box(0); }
extern void eat(int32* p) { consumes blk(p); }
extern void drop1() { consumes box(0); }
void run(int32* p) { consumes blk(p);  consumes 2 of box(0); produces box(0); } by { let { q: x } = unfold(box(0));  step_until(function.exit); close(); }
