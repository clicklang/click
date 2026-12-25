struct bx { int *p; int v; };
int *gp; int g; struct bx gb;
void s7(int *a); void s5(int *a); void any(int *a); void set2(int **a); void nop(void); int rd(int *a);
void sg(void);
static void i7(int *a) { *a = 7; }
static void i5(int *a) { *a = 5; }
void link(struct bx *b, int *p); void setp(int **a, int *p); int *id(int *p); struct bx mkv(int *p) { struct bx b; b.p = p; b.v = 1; return b; } int **mk2(int *p); struct bx *mk(int *p); void setg(int *p); void cpb(struct bx *a, struct bx *b);
int f(void) { g = 2; struct bx b; b.p = 0; b.v = 1; link(&b, &g); i7(b.p); i5(b.p); return g == *(&g); }