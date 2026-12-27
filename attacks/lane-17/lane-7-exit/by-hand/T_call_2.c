struct s { int *d; int n; };
struct t { int a; int b; int c; };
void mv(struct s *p, int *b);
void f(struct s *p, int *a, int *b, int i, int n) { mv(p, b); }
