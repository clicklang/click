struct Shape { virtual int area(int scale) const noexcept = 0; };
int total(const Shape& shape, int scale) noexcept { return shape.area(scale); }
struct Good : Shape { int area(int scale) const noexcept override { return scale + 1; } };
int caller(const Good& bad, int scale) noexcept { return total(bad, scale); }
