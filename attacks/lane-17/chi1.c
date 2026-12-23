struct v { int len; int *d; };
int f(struct v *n, int *d, int *slot) { n->len = 2; return 1; }
