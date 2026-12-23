constexpr int pick() noexcept { return 2; }
int g(int n = pick()) noexcept { return n; }
int f() noexcept { return g(); }
