target "x86_64-unknown-linux-gnu"; runtime "modeled-pthread"; verifying "t.c";
resource cell(q: struct s*) { owns uninitialized(*q); }
void *worker(void *p) { owns cell((p as (struct s*))); } by { step(); step(); step(); unfold(cell(q)); step(); step(); fold(cell(q)); step(); close(); }
int32 run(struct s* x) { owns uninitialized(*x); ensures result == result; } by { step(); step(); step(); fold(cell(x)); step(); step(); step(); branch { true => { step(); unfold(cell(x)); step_until(function.exit); close(); } false => { } } step(); unfold(cell(x)); step_until(function.exit); close(); }
