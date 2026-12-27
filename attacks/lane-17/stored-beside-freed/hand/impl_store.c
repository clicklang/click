int *make(void); void drop(int *p); void scr(int **o, int *p); void own(int **o); void ownb(int **o, int *b);
int f(int **a, int *z) { a[0] = z; return 0; }
