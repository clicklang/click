int g(int n = __builtin_LINE()) noexcept { return n; }
int f() noexcept {
 return g(); }
