# case

```cpp filename=t.cpp function=caller profile=normal_only
struct Shape { virtual int area(int scale) const noexcept = 0; };
struct Square : Shape { int side; explicit Square(int s) noexcept : side(s) {} int area(int scale) const noexcept override { return 1; } };
int ask(const Shape& s) noexcept { return s.area(3); }
int caller() noexcept { Square q(3); return ask(q); }
```

```click
verifying "t.cpp";
extern int Shape::area(int scale) const { ensures 0 < result; }
Square::Square(int s) { owns this->side; ensures this->side == s; }
int Square::area(int scale) const { ensures 0 < result; }
int ask(const Shape& s) { ensures 0 < result; }
int caller() { ensures 0 < result; }
```

```expect
pass
```
