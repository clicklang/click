struct pool { int *base; int n; };
int f(struct pool *p, int *x) { int i = 0; while (i < 4) { if (p->base + i == x) return 1; i = i + 1; } return 0; }
