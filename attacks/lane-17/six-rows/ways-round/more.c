struct s { int *d; int n; };
struct box { int *v; int n; };
void nop(void);
void onearm(struct s *p, int *x, int c0) { if (c0) { p->n = 1; } nop(); }
void ifchild(int *n, int *d, int *z) { *n = 1; }
void viewlen(int *n, int *d, int *z, int *q) { *q = 1; }
void index(int *n, int *d, int *z, int *q) { *q = 1; }
void named(struct box *p, int *z) { p->n = 1; }
void nested(struct s *p, struct s *m, int *z) { p->n = 1; m->n = 1; }
