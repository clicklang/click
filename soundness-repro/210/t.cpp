struct Shape { virtual int get() noexcept = 0; };
struct Square : Shape { int* p; int get() noexcept override { return 3; } };
void f(Shape& s, int* p) noexcept { *p = 9; int r = s.get(); }
int caller(Square& q, int* p) noexcept { f(q, p); return p[0]; }
