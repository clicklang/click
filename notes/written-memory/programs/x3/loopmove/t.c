struct vec { int *data; int len; int cap; }; int f(struct vec *o) { while (o->len < o->cap) { o->len = o->len + 1; } return 0; }
