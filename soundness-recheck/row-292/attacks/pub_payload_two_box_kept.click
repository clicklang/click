target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "pub_payload_two_box_kept.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
resource two(k: int32) { owns box(k); owns box(k); }
extern void get() { produces box(0); }
void run(struct ch* c, struct ch* d) { consumes subscriber(&c->ready, two(0)); owns two(0); }
