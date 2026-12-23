__attribute__((target("default"))) int g(int x) noexcept { return 1; }
__attribute__((target("avx2"))) int g(int x) noexcept { return 2; }
int f() noexcept { return g(1); }
