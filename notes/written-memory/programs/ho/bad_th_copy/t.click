target "x86_64-unknown-linux-gnu"; runtime "modeled-pthread"; verifying "t.c";
resource cell(q: int32*) { owns uninitialized(*q); }
void *worker(void *p) { owns cell((p as (int32*))); } by { step(); step(); unfold(cell(q)); step(); step(); fold(cell(q)); step(); close(); }
int32 run(int32* x) { owns uninitialized(x[0..1]); ensures result == result; } by { step(); step(); fold(cell(x)); step(); step(); step(); branch { true => { step(); unfold(cell(x)); step_until(function.exit); close(); } false => { } } step(); unfold(cell(x)); step_until(function.exit); close(); }
