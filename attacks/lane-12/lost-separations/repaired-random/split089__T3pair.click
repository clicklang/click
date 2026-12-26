import click::separation;
verifying "split089__T3pair.c";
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
with (R(n)) {
step();
step();
have n->data == w by { close(); }
}
let p1 = statement(3).entry;
have separate(R(n), R(m)) by { close(); }
with (R(m)) {
step();
have m->data == d1 by { close(); }
}
step();
have separate(at(p1, R(n)), at(p1, R(m))) by { close(); }
step_until(function.exit);
close();
}
