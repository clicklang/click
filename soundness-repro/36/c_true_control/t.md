# case

```cpp filename=t.cpp function=caller profile=normal_only
struct Shape { virtual int area(int scale) const noexcept = 0; };
int total(const Shape& shape, int scale) noexcept { return shape.area(scale); }
struct Good : Shape { int area(int scale) const noexcept override { return scale + 1; } };
int caller(const Good& bad, int scale) noexcept { return total(bad, scale); }
```

```click
import "interfaces/v.interface.click";
verifying "t.cpp";
int total(const Shape& shape, int scale) { requires 0 <= scale and scale <= 1000; ensures 0 < result; }
int caller(const Good& bad, int scale) { requires 0 <= scale and scale <= 1000; ensures 0 < result; }
int Good::area(int scale) const { requires 0 <= scale and scale <= 1000; ensures scale < result and result <= 2000; }
```

```expect
pass
```
