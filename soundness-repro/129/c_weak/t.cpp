__attribute__((weak)) int g(int x) noexcept { return 1; }
int f() noexcept { return g(1); }
