struct rec { int len; int *data; struct rec *next; };
void f(struct rec *n, int *q, int *z) {
    n->next = n->next;
    *q = 1;
}
