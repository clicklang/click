import click::separation;
verifying "field229__T2pair.c";
resource R(p: struct vec*) { field cap: int32; owns *p; owns p->data[0..4]; fact p->cap == cap; }
void touch(int32* x) { owns *x; } by { step_until(function.exit); close(); }
void f(struct vec* n, struct vec* m, int32* q, int32* z, int32* c, int32* d1, int32* d2, int32* w) {
owns l1: R(n);
owns l2: R(m);
owns *q;
consumes w[0..4];
requires n->data == d1;
requires m->data == d2;
requires separate(l1, memory(*z));
requires contains(l1, memory(*c));
} by {
step();
step();
unfold(l1);
with (l2) {
step();
step();
step();
step();
have m->data == d2 by { close(); }
}
step();
have n->data == d1 by { close(); }
fold(l1);
with (l1) {
unfold(l2);
step();
have m->data == d2 by { close(); }
fold(l2);
step();
have n->data == w by { close(); }
}
have separate(at(function.entry, l1), at(function.entry, l2)) by { close(); }
have separate(l2, at(function.entry, l1)) by { close(); }
let p1 = statement(8).entry;
step_until(function.exit);
close();
}
