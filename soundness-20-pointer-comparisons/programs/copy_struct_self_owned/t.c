struct v { int *d; int n; };
int f(struct v *a, struct v *b) { if (a->d == b->d) return 1; return 0; }
