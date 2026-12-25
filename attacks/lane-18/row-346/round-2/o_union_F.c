union u { int len; unsigned raw; };
void f(union u *n, int *d, int *slot) { n->raw = 2; }
