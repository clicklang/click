verifying "t.c";
int32 f(struct ring* r) { views *r; ensures result == 0 or result == 1; requires r->rd == r->wr or address(r->rd) != address(r->wr); }
