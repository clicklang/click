target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "pub_two_boxes_sub_kept_one_lost.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
extern void get() { produces box(0); }
void run(struct ch* c, struct ch* d) { owns subscriber(&c->ready, box(0)); consumes 2 of box(0); produces box(0); }
