struct vec { int *data; unsigned long len; unsigned long cap; };
void f(struct vec *o) { o->len = o->len - 1; }
