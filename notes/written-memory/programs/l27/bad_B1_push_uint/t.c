struct vec { int *data; unsigned len; unsigned cap; };
void f(struct vec *o, int x) { o->len = o->len + 1; }
