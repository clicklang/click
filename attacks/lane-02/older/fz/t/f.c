int **mk(int *p); void dropp(int **p);
int f(int *o) { int x = 5; int **d = mk(o); **d = 3; int r = *(&x); dropp(d); return r; }
