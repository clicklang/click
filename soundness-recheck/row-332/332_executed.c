char gc[6];
int f(void) { int *p = (int *)(void *)gc; int *q = p + 100; return 0; }
