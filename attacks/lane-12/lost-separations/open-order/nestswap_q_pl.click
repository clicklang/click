import click::separation;
verifying "nestswap_q_pl.c";
resource R(p: struct vec*) { owns *p; owns p->data[0..4]; }
void f(struct vec* n, struct vec* m, int32* q, int32* d1, int32* d2, int32* w) { owns R(n); owns R(m); owns *q; consumes w[0..4]; requires n->data == d1; requires m->data == d2; } by { with (R(n)) { with (R(m)) { step(); } } have separate(R(n), at(function.entry, R(m))) by { close(); } step_until(function.exit); close(); }
