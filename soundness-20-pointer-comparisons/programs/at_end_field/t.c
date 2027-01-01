struct buf { int *cur; int *end; };
int f(struct buf *b) { return b->cur == b->end; }
