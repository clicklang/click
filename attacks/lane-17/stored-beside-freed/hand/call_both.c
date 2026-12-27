int *make(void); void drop(int *p); void scr(int **o, int *p); void own(int **o); void ownb(int **o, int *b);
int f(int **a, int *z) { int *o = a[0]; own(a); drop(o); drop(a[0]); return 0; }
