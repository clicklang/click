template<class T> int pick(int x) noexcept { return 1; }
template<class T> struct Cell { T value; int kind() const noexcept { return pick<T>(0); } };
int caller(const Cell<int>& c) noexcept { return c.kind(); }
