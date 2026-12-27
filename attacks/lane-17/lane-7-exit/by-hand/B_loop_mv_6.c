struct s { int *d; int n; };
struct t { int a; int b; int c; };
void f(struct s *p, int *a, int *b, int k) { int i = 0; while (i < 3) { p->d = b + i; i = i + 1; } }
