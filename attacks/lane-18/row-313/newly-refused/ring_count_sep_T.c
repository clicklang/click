struct ring { int head; int count; int cap; int *slots; };
int f(struct ring *r, int *y) { r->count = 0; return 0; }
