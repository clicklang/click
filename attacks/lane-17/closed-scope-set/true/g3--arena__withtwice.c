struct arena { unsigned char *base; int used; int cap; };
void f(struct arena *n, int *q, int *z, int k) {
    *q = 1;
    *q = 2;
    *q = 3;
}
