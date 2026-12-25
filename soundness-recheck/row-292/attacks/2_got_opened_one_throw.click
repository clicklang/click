verifying "2_got_opened_one_throw.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
extern void get() { produces box(0); }
extern void drop1() { consumes box(0); }
extern void may(int32* x) throws int32 { owns x[0]; }
int32 run(int32* x) throws int32 { owns x[0]; } by { step(); let { q: y } = unfold(box(0)); outcomes { returned => { step_until(function.exit); close(); } threw => { close(); } } }
