import click::separation;
verifying "plain406__T3pair.c";
resource R(p: struct vec*) { owns *p; owns p->data[0..4]; }
void touch(int32* x) { owns *x; } by { step_until(function.exit); close(); }
void f(struct vec* n, struct vec* m, int32* q, int32* z, int32* c, int32* d1, int32* d2, int32* w) {
owns R(n);
owns R(m);
owns *q;
consumes w[0..4];
requires n->data == d1;
requires m->data == d2;
requires separate(R(n), memory(*z));
requires contains(R(n), memory(*c));
} by {
step();
step();
unfold(R(n));
have n->data == d1 by { close(); }
fold(R(n));
with (R(n)) {
step();
have n->data == d1 by { close(); }
}
unfold(R(m));
step();
have m->data == w by { close(); }
fold(R(m));
have separate(R(n), R(m)) by { close(); }
have separate(at(function.entry, R(n)), R(m)) by { close(); }
step_until(function.exit);
close();
}
