struct vec { int *data; int len; int cap; };
void vpush(struct vec *v, int x, int *log) { v->data[v->len] = x; v->len = v->len + 1; *log = x; }
