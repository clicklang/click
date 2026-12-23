void grow(int *p, int *q) { *q = 5; p[1] = 7; }
int witness(int *a, int *q) { a[1] = 5; *q = 1; grow(a, q); return a[1]; }
