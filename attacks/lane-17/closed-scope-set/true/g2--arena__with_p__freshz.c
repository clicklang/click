struct arena { unsigned char *base; int used; int cap; };
void f(struct arena *n, int *q, int *z) {
    n->used = 0;
    *q = 1;
}
