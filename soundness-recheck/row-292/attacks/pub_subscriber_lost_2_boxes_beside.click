target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "pub_subscriber_lost_2_boxes_beside.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
extern void get() { produces box(0); }
void run(struct ch* c, struct ch* d) { consumes subscriber(&c->ready, box(0)); owns 2 of box(0); }
