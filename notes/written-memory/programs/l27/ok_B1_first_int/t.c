struct vec { int *data; int len; int cap; };
int f(struct vec *o) { int r = o->data[0]; return r; }
