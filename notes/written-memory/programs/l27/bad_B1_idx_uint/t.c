struct vec { int *data; unsigned len; unsigned cap; };
int f(struct vec *o, unsigned i) { int r = o->data[i]; return r; }
