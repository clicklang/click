verifying "t.c";
int32 f(struct v* a, struct v* b) { owns *a; views *b; ensures result == 0 or result == 1; requires a->d == b->d or address(a->d) != address(b->d); }
