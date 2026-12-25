target "x86_64-unknown-linux-gnu"; runtime "modeled-pthread"; verifying "t.c";
resource cell(q: struct h*) { owns *q; owns allocation(q->p, 4); owns uninitialized(q->p[0..1]); }
void *worker(void *a) { owns cell((a as (struct h*))); } by { step(); step(); step(); step(); branch { true => { step(); close(); } false => { } }  unfold(cell(q)); step(); step(); fold(cell(q)); step(); close(); }
int32 run(struct h* x) { owns *x; owns allocation(x->p, 4); owns x->p[0..1]; ensures result == result; } by { step(); fold(cell(x)); step(); step(); step(); branch { true => { unfold(cell(x)); step_until(function.exit); close(); } false => { } } step(); unfold(cell(x)); step_until(function.exit); close(); }
