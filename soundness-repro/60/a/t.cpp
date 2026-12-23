constexpr int pick() noexcept { return __builtin_is_constant_evaluated() ? 1 : 2; }
int g(int n = pick()) noexcept { return n; }
int f() noexcept { return g(); }
