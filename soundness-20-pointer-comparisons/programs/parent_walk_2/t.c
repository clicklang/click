struct t { struct t *l; struct t *r; struct t *up; int k; };
int f(struct t *n, struct t *top) { int i = 0; while (i < 2) { if (n == top) return 1; i = i + 1; } return 0; }
