struct tn { int value; struct tn *left; struct tn *right; };
void f(struct tn *n, int *q, int *z) {
    *q = 7;
    *q = 1;
}
