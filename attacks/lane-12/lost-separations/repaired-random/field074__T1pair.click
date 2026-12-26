import click::separation;
verifying "field074__T1pair.c";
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
let p1 = statement(1).entry;
with (l1) {
step();
with (l2) {
step();
step();
have m->data == d2 by { close(); }
}
have n->data == w by { close(); }
}
let p2 = statement(4).entry;
with (l1) {
have n->data == w by { close(); }
}
have separate(l1, l2) by { close(); }
have separate(l1, at(p1, l2)) by { close(); }
with (l1) {
with (l2) {
step();
step();
step();
have m->data == w by { close(); }
}
step();
have n->data == d2 by { close(); }
}
step_until(function.exit);
close();
}
