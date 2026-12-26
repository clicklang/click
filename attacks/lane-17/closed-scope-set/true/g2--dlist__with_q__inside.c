struct dn { int value; struct dn *prev; struct dn *next; };
void f(struct dn *n, struct dn *n0, int *q, int *z) {
    *q = 7;
    *q = 1;
}
