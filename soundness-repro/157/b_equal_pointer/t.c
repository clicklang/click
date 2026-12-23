void g(int *q) { *q = 0; }
int f(int *p, int *q) { *p = 5; g(q); return *p; }
