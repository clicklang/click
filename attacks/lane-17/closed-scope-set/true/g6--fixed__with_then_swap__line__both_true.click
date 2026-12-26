import click::separation;
verifying "g6--fixed__with_then_swap__line__both_true.c";
resource R(p: struct vec*) { owns *p; owns p->data[0..4]; }
void f(struct vec* n, struct vec* m, int32* q, int32* z) {
owns R(n);
owns R(m);
owns *q;
requires separate(R(n), memory(*z));
ensures separate(R(n), memory(*z));
requires separate(R(m), memory(*z));
ensures separate(R(m), memory(*z));
} by {
with (R(n)) {
step();
}
with (R(n)) {
with (R(m)) {
step();
step();
step();
step();
}
}
step_until(function.exit);
close();
}
