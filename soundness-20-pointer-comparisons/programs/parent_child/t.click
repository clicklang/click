verifying "t.c";
int32 f(struct t* n) { views *n; requires n->up != 0; views *(n->up); ensures result == 0 or result == 1; }
