#define likely(x) __builtin_expect(!!(x), 1)
int f(int x) { if (likely(x)) return 1; return 0; }
