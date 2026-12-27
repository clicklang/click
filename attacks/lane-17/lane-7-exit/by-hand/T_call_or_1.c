struct s { int *d; int n; };
struct t { int a; int b; int c; };
void mvx(struct s *p, int *a, int *b);
void f(struct s *p, int *a, int *b, int i, int n) { mvx(p, a, b); }
