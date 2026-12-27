struct s { int *d; int n; };
struct t { int a; int b; int c; };
void give(int *b); void mk(struct s *p);
void f(struct s *p, int *a, int *b, int i, int n) { give(b); mk(p); }
