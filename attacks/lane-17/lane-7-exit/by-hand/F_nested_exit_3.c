struct s { int *d; int n; };
struct t { int a; int b; int c; };
struct w { struct s *p; };
void f(struct w *q, struct s *p, int *a, int *b) { q->p->n = 3; }
