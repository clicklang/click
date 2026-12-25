struct vec { int *data; int len; int cap; };
void f(struct vec *v, int *q) { *q = 1; v->data[0] = 2; *q = 3; }
