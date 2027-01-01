verifying "t.c";
int32 f(struct t* n, struct t* top) { views *n; ensures result == 0 or result == 1; requires n == top or address(n) != address(top); }
