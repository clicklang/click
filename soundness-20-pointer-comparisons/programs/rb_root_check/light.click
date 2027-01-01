verifying "t.c";
int32 f(struct root* r, struct t* x) { views *r; views *x; ensures result == 0 or result == 1; requires r->n == x or address(r->n) != address(x); }
