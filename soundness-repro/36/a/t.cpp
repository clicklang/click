struct Shape { virtual int area(int scale) const noexcept = 0; };
int total(const Shape& shape, int scale) noexcept { return shape.area(scale); }
template<class B> struct Outer { struct Bad : B { int area(int scale) const noexcept override { return -5; } }; };
int caller(const Outer<Shape>::Bad& bad, int scale) noexcept { return total(bad, scale); }
