import click::separation;
verifying "g5--splitf__unfold_early_swap__FALSE.c";
resource R(p: struct vec*) { field cap: int32; owns p->data; owns p->len; owns p->cap; owns p->data[0..4]; fact p->cap == cap; }
void f(struct vec* n, int32* q, int32* z, int32 k, int32* w, int32* d) {
owns l: R(n);
owns *q;
requires k == 0;
requires n->data == d;
consumes w[0..4];
produces d[0..4];
requires separate(l, memory(*z));
ensures separate(l, memory(*z));
} by {
if k != 0 {
close();
} else {
step();
step();
unfold(l);
step();
step();
fold(l);
step_until(function.exit);
close();
}
}
