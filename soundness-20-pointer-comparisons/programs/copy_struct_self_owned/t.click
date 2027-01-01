verifying "t.c";
int32 f(struct v* a, struct v* b) { owns *a; views *b; requires 0 < a->n; requires 0 < b->n; owns (a->d)[0..a->n]; views (b->d)[0..b->n]; ensures result == 0 or result == 1; }
