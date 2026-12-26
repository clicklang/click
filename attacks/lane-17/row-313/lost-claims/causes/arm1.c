struct s { int *d; int n; };
void nop(void);
void f(struct s *p, int *x, int c0) { if (c0) { p->n = 1; } nop(); }
