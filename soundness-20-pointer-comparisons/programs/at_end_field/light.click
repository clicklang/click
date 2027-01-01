verifying "t.c";
int32 f(struct buf* b) { views *b; ensures result == 0 or result == 1; requires b->cur == b->end or address(b->cur) != address(b->end); }
