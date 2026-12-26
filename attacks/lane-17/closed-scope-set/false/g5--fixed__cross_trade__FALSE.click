import click::separation;
verifying "g5--fixed__cross_trade__FALSE.c";
resource R(p: struct vec*) { owns *p; owns p->data[0..4]; }
void f(struct vec* n, struct vec* m, int32* q, int32* z, int32 k, int32* w, int32* d) {
owns R(n);
owns R(m);
owns *q;
requires n->data == d;
requires m->data == w;
requires separate(R(n), memory(*z));
ensures separate(R(n), memory(*z));
} by {
unfold(R(n));
unfold(R(m));
step();
step();
fold(R(n));
fold(R(m));
step_until(function.exit);
close();
}
