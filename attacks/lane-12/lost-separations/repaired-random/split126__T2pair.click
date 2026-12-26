import click::separation;
verifying "split126__T2pair.c";
resource R(p: struct vec*) { owns p->data; owns p->len; owns p->cap; owns p->data[0..4]; }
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
with (R(m)) {
step();
have m->data == d2 by { close(); }
}
let p1 = statement(2).entry;
unfold(R(n));
with (R(m)) {
step();
have m->data == d2 by { close(); }
}
step();
have n->data == d1 by { close(); }
fold(R(n));
have separate(R(n), R(m)) by { close(); }
have separate(R(n), at(function.entry, R(m))) by { close(); }
with (R(m)) {
step();
unfold(R(n));
step();
have n->data == d1 by { close(); }
fold(R(n));
have m->data == w by { close(); }
}
let p2 = statement(6).entry;
step_until(function.exit);
close();
}
