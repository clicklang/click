struct n { int x; int z[600000000]; };
int f(struct n *n) { int *p = n->z; return 0; }
