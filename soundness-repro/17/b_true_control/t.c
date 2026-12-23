static int nearzero(double x) { return x < 1e-9; }
int f(void) { return nearzero(5e-10); }
