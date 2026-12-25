struct buf { int len; int *data; };
void f(struct buf *b, int *y) { b->data[0] = 1; }
