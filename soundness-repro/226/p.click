verifying "a.c";
verifying "b.c";
int32 remove(struct node* n) { owns *n; ensures n->v == 7; }
int32 f() { ensures result == 7; }
