struct vec { int *data; int len; int cap; };
int f(struct vec *o, int i) { int r = o->data[i]; return r; }
