import click::separation;
verifying "g6--fixed__keep_with_both__block__other_true.c";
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
with (R(n)) {
with (R(m)) {
step();
step();
step();
}
}
unfold(R(n));
step();
fold(R(n));
step_until(function.exit);
close();
}
