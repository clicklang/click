#define likely(x) __builtin_expect(!!(x), 1)
int f(int x) { return likely(x); }
