struct vec { int *data; unsigned long len; unsigned long cap; };
int f(struct vec *o) { int r = o->data[0]; return r; }
