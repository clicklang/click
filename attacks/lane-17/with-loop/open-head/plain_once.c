void take(int *p); void drop(int *p); int peek(int *p);
int f(int *p, int *q) { int i = 0; *p = 3; while (i < 1) { i = i + 1; take(p); } return 0; }
