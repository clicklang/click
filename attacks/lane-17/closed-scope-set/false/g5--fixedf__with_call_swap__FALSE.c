struct vec { int *data; int len; int cap; };
void touch(int *x) { *x = 5; }
void setdata(struct vec *v, int *x) { v->data = x; }
void f(struct vec *n, int *q, int *z, int k, int *w, int *d) {
    touch(q); setdata(n, w); touch(q);
}
