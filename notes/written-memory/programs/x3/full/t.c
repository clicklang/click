struct vec { int *data; int len; int cap; }; void push(struct vec *o, int x) { o->data[o->len] = x; o->len = o->len + 1; }
