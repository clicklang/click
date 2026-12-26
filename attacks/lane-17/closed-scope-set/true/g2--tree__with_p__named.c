struct tn { int value; struct tn *left; struct tn *right; };
void f(struct tn *n, int *q, int *z) {
    n->value = 3;
    *q = 1;
}
