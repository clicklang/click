target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "t.c";
resource b(q: int32*) { views *q; }
resource st(p: struct k*) { field c: int32*; owns p->q; owns b(p->q); fact p->q == c; }
resource d(q: int32*) { views *q; }
void lend(int32* q) { views *q as input; produces d(q) from input; } by { fold(d(q)); step_until(function.exit); close(); }
void drop(int32* q) { consumes d(q); } by { step_until(function.exit); close(); }
void put(struct k* p, int32* q) { owns a: mutex_use(&p->mu, st(p)); owns d(q); } by { let { guard: g, state: s } = step(pthread_mutex_lock, { access: a }); unfold(s); unfold(d(q)); step(); fold(b(q)); fold(d(q)); let t = fold(st(p), { c: q }); step(pthread_mutex_unlock, { access: a, guard: g, state: t }); step_until(function.exit); close(); }
int32 get(struct k* p) { owns a: mutex_use(&p->mu, st(p)); } by { step(); let { guard: g, state: s } = step(pthread_mutex_lock, { access: a }); unfold(s); unfold(b(p->q)); step(); fold(b(p->q)); let t = fold(st(p), { c: p->q }); step(pthread_mutex_unlock, { access: a, guard: g, state: t }); step(); close(); }
int32 run(struct k* p, int32* first, int32* y) { requires separate(memory(y[0..1]), memory(p->mu)); requires separate(memory(y[0..1]), memory(p->q)); requires separate(memory(y[0..1]), memory(first[0..1])); requires aligned(&p->mu, 8); consumes p->mu; consumes p->q; consumes b(first); consumes *y; consumes allocation(y, 4); } by { step(); step(); let s = fold(st(p), { c: first }); let { lifetime: l } = step(pthread_mutex_init, { state: s }); step(); step(put, { a: l }); step(); step(); step(); step(get, { a: l }); step(); step(pthread_mutex_destroy, { lifetime: l }); step(); close(); }
