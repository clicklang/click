struct s { int *d; int n; };
void setn(struct s *p, int k);
void setd(struct s *p, int *d);
void swp(struct s *p, struct s *q);
void touch(struct s *p);
void nop(void);
void f(struct s *p, struct s *q, int *a, int *b, int *a1, int *a2, int *b1, int *b2, int c0, int c1) { if (c1) { if (c1) { nop(); p->n = 3; p->n = 1; } else { p->n = 3; p->d = a; nop(); } } else { q->d = a1; } nop(); }
