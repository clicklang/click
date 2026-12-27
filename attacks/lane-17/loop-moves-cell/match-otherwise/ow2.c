struct s { int *d; };
void swallow(struct s *h, int *p);
int f(struct s *h, int *p, int *q, int n) { int i = 0; while (1) { i = i + 1; if (n) { swallow(h, p); break; } if (i == 2) { break; } } return 0; }
