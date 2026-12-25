target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
import click::separation;
verifying "thr_u_F.c";
resource vec(c: struct cell*) { owns c->n; owns c->d; owns (c->d)[0..c->n]; }
void *worker(void *argument) { owns vec(argument as (struct cell *)); consumes ((argument as (struct cell *))->d)[1..2]; requires (argument as (struct cell *))->n == 1; ensures (argument as (struct cell *))->n == 2;  } by { step(); step(); have c->n == 1 by close(); unfold(vec(c)); step(); have c->n == 2 by close(); fold(vec(c)); step_until(function.exit); close(); }
int32 run(struct cell* c, int32* slot) { consumes vec(c); consumes (c->d)[1..2]; requires c->n == 1; requires slot == &(c->d)[1]; requires separate(vec(c), memory(*slot)); produces c->n; produces c->d; produces (c->d)[0..2]; } by { step(); step(); branch { true => { unfold(vec(c)); step_until(function.exit); close(); } false => { } } step(); have separate(vec(c), memory(*slot)) by close(); unfold(vec(c)); step_until(function.exit); close(); }