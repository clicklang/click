struct bx { int *p; int v; };
struct bx *mk(int *p); void dropb(struct bx *p);
void swp(int *a, int *b) { int t = *a; *a = *b; *b = t; }
void s5(int *a);
void s7(int *a);
int f(void) { int x = 2; struct bx *d = mk(&x); x = 7; s5(d->p); int r = x; dropb(d); return r; }