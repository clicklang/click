struct vec { int *data; int len; int cap; };
int h(int *p, int n) { return p[0]; }
int g(struct vec *o) { if (o->len <= 0) return 0; return h(o->data, o->len); }
