struct vec { int *data; unsigned long len; unsigned long cap; };
int f(struct vec *o, unsigned long i) { int r = o->data[i]; return r; }
