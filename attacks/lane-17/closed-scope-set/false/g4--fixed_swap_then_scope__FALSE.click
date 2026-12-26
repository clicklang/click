import click::separation;
verifying "g4--fixed_swap_then_scope__FALSE.c";
resource fixed(p: struct vec*) { owns *p; owns p->data[0..4]; }
void f(struct vec* n, int32* q, int32* z, int32* m, int32* d) {
owns fixed(n);
owns *q;
requires n->data == d;
consumes m[0..4];
produces d[0..4];
requires separate(fixed(n), memory(*z));
ensures separate(fixed(n), memory(*z));
} by {
unfold(fixed(n));
step();
fold(fixed(n));
with (fixed(n)) {
step();
}
step_until(function.exit);
close();
}
