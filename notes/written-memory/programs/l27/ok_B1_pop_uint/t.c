struct vec { int *data; unsigned len; unsigned cap; };
void f(struct vec *o) { o->len = o->len - 1; }
