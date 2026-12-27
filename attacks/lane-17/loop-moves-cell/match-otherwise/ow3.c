struct s { int *d; };
void swallow(struct s *h, int *p);
int f(struct s *h, int *p, int *q, int n) { int i = 0; while (i < 2) { i = i + 1; if (n) { swallow(h, p); return 1; } } return 0; }
