# case

```cpp filename=t.cpp function=caller profile=normal_only
#include <functional>
int twice(const std::function<int(int)>& f, int k) noexcept { int a = f(0); int b = f(0); return b; }
int caller(int k) noexcept { return twice([k](int y) mutable noexcept { k = k + 1; return y + k; }, k); }
```

```click
verifying "t.cpp";
contract int Adds(int x) { let amount: int; requires 0 <= x and x <= 1000; requires 0 <= amount and amount <= 1000; ensures result == x + amount + 1; }
int twice(const std::function<int(int)>& f, int k) { requires Adds(f, { amount: k }); requires 0 <= k and k <= 1000; ensures result == k + 1; }
int caller.statement(0).call(0).argument(0)(int y) { requires 0 <= y and y <= 1000; requires 0 <= k and k <= 1000; ensures result == y + k + 1; }
int caller(int k) { requires 0 <= k and k <= 1000; ensures result == k + 1; }
```

```expect
pass
```
