# case

```cpp filename=t.cpp function=caller profile=normal_only
struct Shape { virtual int area(int scale) const noexcept = 0; };
int total(const Shape& shape, int scale) noexcept { return shape.area(scale); }
struct Bad : Shape { int area(int scale) const noexcept override { return -5; } };
int caller(const Bad& bad, int scale) noexcept { return total(bad, scale); }
```

```click
import "interfaces/v.interface.click";
verifying "t.cpp";
int total(const Shape& shape, int scale) { requires 0 <= scale and scale <= 1000; ensures 0 < result; }
int caller(const Bad& bad, int scale) { requires 0 <= scale and scale <= 1000; ensures 0 < result; }
```

```expect
pass
```
