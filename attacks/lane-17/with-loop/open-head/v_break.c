void take(int *p); void drop(int *p); int peek(int *p);
int f(int *p, int *q) { int i = 0; while (i < 3) { i = i + 1; take(p); if (i == 2) { break; } } return 0; }
