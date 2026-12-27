void take(int *p); void drop(int *p); int peek(int *p);
int f(int *p, int *q) { *p = 3; take(p); take(p); return 0; }
