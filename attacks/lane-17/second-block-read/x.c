struct s { int *p; };
static int g;
int a(void) { int i; struct s v; struct s *q; q = &v; i = 0; v.p = &i; i = 1; return 1; }
int b(void) { int i; int *p; int **q; q = &p; i = 0; p = &i; i = 1; return 1; }
int c(int *n) { int *v[1]; v[0] = n; *n = 1; return 1; }
int d(void) { int *v[1]; v[0] = &g; g = 1; return 1; }
