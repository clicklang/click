int g(int *p, int *q) { *q = 9; return *p; }
int run(int *p, int *q) { *p = 7; return g(p, q); }
