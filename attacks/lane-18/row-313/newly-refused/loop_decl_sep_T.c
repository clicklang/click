struct buf { int len; int *data; };
int f(struct buf *b, int *y, int n) { int i = 0; while (i < n) { b->data[0] = i; i = i + 1; } return 0; }
