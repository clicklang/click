target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_2_to_1_2_of_box_0.c";
resource blk(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource box(k: int32) { let q: int32* where 0 == 0; owns blk(q); }
resource st(p: struct h*) { field n: int32; owns p->v; owns 2 of box(0); fact p->v == n; }
extern void get() { produces box(0); }
void run(struct h* p) { owns access: mutex_use(&p->mu, st(p)); consumes 2 of box(0); produces box(0); } by { let { guard: guard, state: held } = step(pthread_mutex_lock, { access: access }); unfold(held);  let next = fold(st(p), { n: p->v }); step(pthread_mutex_unlock, { access: access, guard: guard, state: next }); step_until(function.exit); close(); }
