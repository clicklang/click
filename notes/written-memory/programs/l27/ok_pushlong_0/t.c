struct vec { int *data; long len; long cap; };
void f(struct vec *o, int x) { o->data[o->len] = x; o->len = o->len + 1; }

