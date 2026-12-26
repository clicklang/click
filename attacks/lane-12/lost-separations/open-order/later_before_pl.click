import click::separation;
verifying "later_before_pl.c";
resource R(p: struct vec*) { owns *p; owns p->data[0..4]; }
void f(struct vec* n, struct vec* m, int32* q, int32* d1, int32* d2, int32* w) { owns R(n); owns R(m); owns *q; consumes w[0..4]; requires n->data == d1; requires m->data == d2; } by { have separate(R(n), R(m)) by { close(); } with (R(m)) { step(); } unfold(R(n)); have n->data == d1 by { close(); } fold(R(n)); step_until(function.exit); close(); }
