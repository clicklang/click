verifying "t.c";
int32 f(struct t* n) { views *n; views *(n->up); ensures result == 0 or result == 1; requires n->up->l == n or address(n->up->l) != address(n); }
