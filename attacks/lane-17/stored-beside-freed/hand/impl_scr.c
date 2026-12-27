int *make(void); void drop(int *p); void scr(int **o, int *p); void own(int **o); void ownb(int **o, int *b);
int f(int **a, int *z) { int *m = make(); scr(a, m); return 0; }
