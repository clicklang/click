struct vec { int *data; int len; int cap; }; void grow(struct vec *o); int f(struct vec *o) { int n; n = o->len; grow(o); return o->data[n]; }
