extern int *same(int *p);
int f(void) { int x = 1; int *a = same(&x); a[0] = 7; return x; }
