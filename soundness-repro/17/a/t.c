static int iszero(double x) { return x < 1e-9; }
int f(void) { return iszero(5e-10); }
