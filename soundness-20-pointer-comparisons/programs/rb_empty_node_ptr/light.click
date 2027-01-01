verifying "t.c";
int32 f(struct t* n) { views *n; ensures result == 0 or result == 1; requires n->up == n or address(n->up) != address(n); }
