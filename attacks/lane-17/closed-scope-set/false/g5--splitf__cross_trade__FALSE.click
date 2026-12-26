import click::separation;
verifying "g5--splitf__cross_trade__FALSE.c";
resource R(p: struct vec*) { field cap: int32; owns p->data; owns p->len; owns p->cap; owns p->data[0..4]; fact p->cap == cap; }
void f(struct vec* n, struct vec* m, int32* q, int32* z, int32 k, int32* w, int32* d) {
owns l: R(n);
owns l2: R(m);
owns *q;
requires n->data == d;
requires m->data == w;
requires separate(l, memory(*z));
ensures separate(l, memory(*z));
} by {
unfold(l);
unfold(l2);
step();
step();
fold(l);
fold(l2);
step_until(function.exit);
close();
}
