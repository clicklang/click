import click::separation;
verifying "plain367__T1pair.c";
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
step();
step();
have n->data == d1 by { close(); }
fold(R(n));
let p1 = statement(3).entry;
with (R(m)) {
step();
step();
have m->data == w by { close(); }
}
have separate(at(function.entry, R(n)), at(function.entry, R(m))) by { close(); }
have separate(at(p1, R(n)), at(function.entry, R(m))) by { close(); }
step_until(function.exit);
close();
}
