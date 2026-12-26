import click::separation;
verifying "g4--vec_unfold_q_grow__FALSE.c";
resource vec(p: struct vec*) { owns *p; owns p->data[0..p->cap]; fact 0 <= p->len; fact 1 <= p->cap; fact p->cap <= 1000; }
void f(struct vec* n, int32* q, int32* z, int32* m, int32* d) {
owns vec(n);
owns *q;
requires n->cap < 1000;
consumes n->data[n->cap..n->cap + 1];
requires separate(vec(n), memory(*z));
ensures separate(vec(n), memory(*z));
} by {
unfold(vec(n));
step();
step();
fold(vec(n));
step_until(function.exit);
close();
}
