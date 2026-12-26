import click::separation;
verifying "g6--splitf__with_then_swap__block__other_FALSE.c";
resource R(p: struct vec*) { field cap: int32; owns p->data; owns p->len; owns p->cap; owns p->data[0..4]; fact p->cap == cap; }
void f(struct vec* n, struct vec* m, int32* q, int32* z) {
owns l: R(n);
owns l2: R(m);
owns *q;
requires separate(l2, memory(*z));
ensures separate(l2, memory(*z));
} by {
step();
step();
with (l) {
step();
}
with (l) {
with (l2) {
step();
step();
step();
step();
}
}
unfold(l);
step();
fold(l);
step_until(function.exit);
close();
}
