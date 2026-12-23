void touch(int *p) { *p = 5; }
int f(void) { int y = 1; touch(&y); return y; }
