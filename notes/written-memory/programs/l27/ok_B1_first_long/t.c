struct vec { int *data; long len; long cap; };
int f(struct vec *o) { int r = o->data[0]; return r; }
