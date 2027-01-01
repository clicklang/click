verifying "t.c";
int32 f(struct t* n, struct t* stop) { views *n; ensures result == 0 or result == 1; requires n->up == stop or address(n->up) != address(stop); }
