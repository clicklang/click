void grow(int *p, int *q) { p[0] = 7; }
int witness(int *a, int *q) { a[1] = 5; *q = 1; grow(a, q); return a[1]; }
