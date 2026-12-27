struct s { int *d; int n; };
struct t { int a; int b; int c; };
struct u { unsigned char *d; int n; };
void f(struct u *p, unsigned char *a, unsigned char *b, int *w) { p->n = 6; }
