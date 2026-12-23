int *make(int n);
void drop(int *p);
int f(int *o) { int *p = make(1); drop(p); int *q = make(2); int r = 0; if (o == q) { r = 1; } drop(q); return r; }
