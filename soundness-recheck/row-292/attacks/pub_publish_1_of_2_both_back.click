target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "pub_publish_1_of_2_both_back.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
extern void get() { produces box(0); }
int32 run(struct ch* c) { consumes c->ready; requires aligned(&c->ready, 4); consumes 2 of box(0); produces box(0); produces subscriber(&c->ready, box(0)); } by { step(atomic_init, { payload: box(0) }); step(); step_until(function.exit); close(); }
