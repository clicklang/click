int *mk(void); int *any(void); void touch(int *a); void fi(int *a); void drop(int *a);
int t(void) { int *b = mk(); int *q = any(); *q = 5; touch(b); int r = *b; drop(q); fi(b); return r; }
