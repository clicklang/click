static int one(int x) { return 1; }
static int two(int x) { return 2; }
int f(void) { int (*fp)(int) = one; int (*fq)(int) = two; return fp((fp = two) == fq); }
