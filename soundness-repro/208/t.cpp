#include <functional>
int twice(const std::function<int(int)>& f, int k) noexcept { int a = f(0); int b = f(0); return b; }
int caller(int k) noexcept { return twice([k](int y) mutable noexcept { k = k + 1; return y + k; }, k); }
