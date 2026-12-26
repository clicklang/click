import click::separation;
verifying "g6--fixed__other_then_swap__block__other_FALSE.c";
resource R(p: struct vec*) { owns *p; owns p->data[0..4]; }
void f(struct vec* n, struct vec* m, int32* q, int32* z) {
owns R(n);
owns R(m);
owns *q;
requires separate(R(m), memory(*z));
ensures separate(R(m), memory(*z));
} by {
step();
step();
unfold(R(m));
step();
fold(R(m));
unfold(R(n));
unfold(R(m));
step();
step();
step();
step();
fold(R(n));
fold(R(m));
unfold(R(n));
step();
fold(R(n));
step_until(function.exit);
close();
}
