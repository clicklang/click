int gx; int gy;
int f(int *a, int *b) { return 1; }
void mk(int *p) { }
int run(void) { mk(&gx); return f(&gx, &gy); }
