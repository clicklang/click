int g(int **pp, int *x) { return *pp + 1 == x; }
int f(int **pp, int *r, int *x) { return g(pp, x); }
