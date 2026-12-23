struct Shape { virtual int area(int scale) const noexcept = 0; };
int total(const Shape& shape, int scale) noexcept { return shape.area(scale); }
struct Bad : Shape { int area(int scale) const noexcept override { return -5; } };
int caller(const Bad& bad, int scale) noexcept { return total(bad, scale); }
