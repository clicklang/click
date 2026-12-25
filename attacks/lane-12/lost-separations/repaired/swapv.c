struct vec { int *data; int len; int cap; };
void f(struct vec *v, int *q, int *z) { int t = v->data[0]; v->data[0] = *q; *q = t; }
