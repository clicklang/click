void via(int **o, int v) { **o = v; }
void tc(int *p) { *p = 6; }
int f(void) { int x = 5; int y = 2; int *p = &y; tc(&x); via(&p, 5); return y; }
