import click::separation;
verifying "g5--fixed__unfold_loop_then_swap__FALSE.c";
resource R(p: struct vec*) { owns *p; owns p->data[0..4]; }
void f(struct vec* n, int32* q, int32* z, int32 k, int32* w, int32* d) {
owns R(n);
owns *q;
requires n->data == d;
consumes w[0..4];
produces d[0..4];
requires separate(R(n), memory(*z));
ensures separate(R(n), memory(*z));
} by {
unfold(R(n));
step_until(loop(0).entry);
loop {
invariant 0 <= i;
invariant i <= 3;
decreases 3 - i;
owns *q;
}
step();
fold(R(n));
step_until(function.exit);
close();
}
