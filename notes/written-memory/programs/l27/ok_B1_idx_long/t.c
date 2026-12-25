struct vec { int *data; long len; long cap; };
int f(struct vec *o, long i) { int r = o->data[i]; return r; }
