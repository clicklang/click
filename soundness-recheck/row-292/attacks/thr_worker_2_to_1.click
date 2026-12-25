target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "thr_worker_2_to_1.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
extern void get() { produces box(0); }
void *worker(void *u) { consumes 2 of box(0); produces box(0); }
int32 run() { consumes 2 of box(0); produces box(0); }
