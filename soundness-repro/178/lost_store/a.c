void mk(int **o, int *p);
int f(int **o) { int x = 1; mk(o, &x); **o = 2; return x; }
