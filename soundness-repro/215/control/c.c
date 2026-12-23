extern int *same(int *p);
int f(void) { int x = 1; int *a = same(&x); int i = 0; while (i < 2) { a[0] = 7; i = i + 1; } return a[0]; }
