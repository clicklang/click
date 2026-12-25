verifying "open_both_fold_one_of_them.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
extern int32* pick() { produces blk(result); }
extern void get() { produces box(0); }
extern void eat(int32* p) { consumes blk(p); }
extern void drop1() { consumes box(0); }
void run(int32* p) { consumes 2 of box(0); owns blk(p); produces box(0); } by { let { q: x } = unfold(box(0)); let { q: y } = unfold(box(0)); fold(box(0)); step_until(function.exit); close(); }
