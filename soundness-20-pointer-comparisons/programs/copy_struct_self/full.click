verifying "t.c";
int32 f(struct v* a, struct v* b) { owns *a; views *b; views (a->d)[0..1]; views (b->d)[0..1]; ensures result == 0 or result == 1; }
