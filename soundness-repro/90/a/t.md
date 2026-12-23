# case

```cpp filename=t.cpp function=caller profile=normal_only
struct Shape { virtual int area(int scale) const noexcept = 0; };
struct Square : Shape { int side; explicit Square(int s) noexcept : side(s) {} int area(int scale) const noexcept override { return 1; } };
const Shape& id(const Shape& s) noexcept { return s; }
const Shape& bad() noexcept { Square q(3); return id(q); }
int caller() noexcept { const Shape& s = bad(); return s.area(3); }
```

```click
verifying "t.cpp";
extern int Shape::area(int scale) const { ensures 0 < result; }
Square::Square(int s) { owns this->side; ensures this->side == s; }
int Square::area(int scale) const { ensures 0 < result; }
const Shape& id(const Shape& s) { ensures &result == &s; }
const Shape& bad() { ensures 0 == 0; }
int caller() { ensures 0 < result; }
```

```expect
pass
```
