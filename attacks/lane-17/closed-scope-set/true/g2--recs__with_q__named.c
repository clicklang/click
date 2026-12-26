struct rec { int len; int *data; struct rec *next; };
void f(struct rec *n, int *q, int *z) {
    *q = 7;
    *q = 1;
}
