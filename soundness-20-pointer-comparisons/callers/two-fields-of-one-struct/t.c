struct two { int x; int y; };
int eq(int *p, int *q) { return p == q; }
int f(struct two *s) { return eq(&s->x, &s->y); }
