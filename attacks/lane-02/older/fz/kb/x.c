int *mk(void); int *any(void); void touch(int *a); void fi(int *a); void drop(int *a);
int t(void) { int *b = mk(); int *q = any(); touch(b); *q = 5; int r = *b; fi(b); drop(q); return r; }
