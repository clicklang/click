struct ring { int head; int count; int cap; int *slots; };
int f(struct ring *r, int *y) { int c = r->count; return c; }
