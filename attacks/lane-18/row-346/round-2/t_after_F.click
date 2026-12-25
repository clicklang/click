target "x86_64-unknown-linux-gnu";
verifying "t_after_F.c";
runtime "modeled-pthread";
import click::separation;
resource vec(c: struct cell*) { owns c->n; owns c->d; owns (c->d)[0..c->n]; }
void *worker(void *argument) { owns (argument as (struct cell *))->n; ensures (argument as (struct cell *))->n == 2; } by { step(); step(); step(); step_until(function.exit); close(); }
int32 run(struct cell* c, int32* slot) { owns vec(c); consumes (c->d)[1..2]; requires c->n == 1; requires slot == &(c->d)[1]; requires separate(vec(c), memory(*slot)); } by { step(); with (vec(c)) { step(); branch { true => { step_until(function.exit); close(); } false => { } } step(); } have separate(vec(c), memory(*slot)) by close(); step_until(function.exit); close(); }