void forge(int *p, int *q) { *q = 5; }
int run(void) { int a = 0; int x = 1; forge(&a, &x); return x; }
