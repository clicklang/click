verifying "t.c";
struct t* f(struct t* n) { views *n; views *(n->up); ensures 0 == 0; requires n->up->l == n or address(n->up->l) != address(n); }
