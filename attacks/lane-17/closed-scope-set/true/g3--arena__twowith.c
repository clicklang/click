struct arena { unsigned char *base; int used; int cap; };
void f(struct arena *n, struct arena *m, int *q) {
    *q = 1;
    *q = 2;
}
