struct vec { int *data; unsigned len; unsigned cap; };
int f(struct vec *o) { int r = o->data[0]; return r; }
