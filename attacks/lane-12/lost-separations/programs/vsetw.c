struct vec { int *data; int len; int cap; };
void vset(struct vec *v, int i, int x, int *log) { v->data[i] = x; *log = i; }
