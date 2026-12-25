target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "pub_hidden_sub_vs_box.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
resource hs(k: int32) { let c: struct ch* where 0 == 0; owns subscriber(&c->ready, box(k)); }
extern void get() { produces box(0); }
void run() { consumes hs(0); owns box(0); }
