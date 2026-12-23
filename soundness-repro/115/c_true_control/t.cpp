int g(int* a) noexcept { *a = 7; return 1; }
int h(int x, int y) noexcept { return x; }
int f() noexcept { int l = 2; int t = l; return h(t, g(&l)); }
