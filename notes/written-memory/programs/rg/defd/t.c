void take(int *q);  int *back(int *q);
int f(void) { int x = 1; take(&x); back(&x); return 0; }
