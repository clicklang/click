import click::separation;
verifying "g4--fixedf_swap_then_scope__FALSE.c";
resource fixedf(p: struct vec*) { field cap: int32; owns *p; owns p->data[0..4]; fact p->cap == cap; }
void f(struct vec* n, int32* q, int32* z, int32* m, int32* d) {
owns l: fixedf(n);
owns *q;
requires n->data == d;
consumes m[0..4];
produces d[0..4];
requires separate(l, memory(*z));
ensures separate(l, memory(*z));
} by {
unfold(l);
step();
fold(l);
with (l) {
step();
}
step_until(function.exit);
close();
}
