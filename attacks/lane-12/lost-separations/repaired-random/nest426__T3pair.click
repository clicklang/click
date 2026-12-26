import click::separation;
verifying "nest426__T3pair.c";
resource In(d: int32*) { owns d[0..4]; }
resource R(p: struct vec*) { owns *p; owns In(p->data); }
void touch(int32* x) { owns *x; } by { step_until(function.exit); close(); }
void f(struct vec* n, struct vec* m, int32* q, int32* z, int32* c, int32* d1, int32* d2, int32* w) {
owns R(n);
owns R(m);
owns *q;
consumes In(w);
requires n->data == d1;
requires m->data == d2;
requires separate(R(n), memory(*z));
requires contains(R(n), memory(*c));
} by {
step();
step();
let p1 = statement(1).entry;
with (R(n)) {
step();
have n->data == d1 by { close(); }
}
with (R(m)) {
step();
step();
have m->data == w by { close(); }
}
have separate(at(function.entry, R(n)), at(function.entry, R(m))) by { close(); }
have separate(R(n), at(function.entry, R(m))) by { close(); }
let p2 = statement(4).entry;
step_until(function.exit);
close();
}
