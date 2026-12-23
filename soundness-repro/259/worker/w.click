target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "w.c";
resource cell(q: int32*) { owns *q; }
extern int32* id(int32* p) { ensures result == p; }
void *worker(void *p) { owns cell((p as (struct holder *))->q); views (p as (struct holder *))->q; } by { step(); step(); unfold(cell(d->q)); step(); fold(cell(d->q)); step(); close(); }
int32 run(struct holder *d) { owns d->q; ensures result == 2 or result == 9; } by { step(); step(); step(); step(); step(); fold(cell(d->q)); step(); step(); step(); branch { true => { step(); close(); } false => {} } step(); unfold(cell(&x)); step(); close(); }
