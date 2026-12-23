verifying "t.c";
int caller(struct P* p, struct P* q) { owns *p; owns *q; ensures result == 4; }
