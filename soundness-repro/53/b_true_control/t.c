static int one(int x) { return 1; }
int f(void) { int (*fp)(int); fp = one; return fp(3); }
