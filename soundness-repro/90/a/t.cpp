struct Shape { virtual int area(int scale) const noexcept = 0; };
struct Square : Shape { int side; explicit Square(int s) noexcept : side(s) {} int area(int scale) const noexcept override { return 1; } };
const Shape& id(const Shape& s) noexcept { return s; }
const Shape& bad() noexcept { Square q(3); return id(q); }
int caller() noexcept { const Shape& s = bad(); return s.area(3); }
