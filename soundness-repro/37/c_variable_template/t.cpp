template<class T> inline constexpr long tag = 1;
template<> inline constexpr long tag<int> = 2;
template<class T> struct Cell { T value; long kind() const noexcept { return tag<T>; } };
long caller(const Cell<int>& c) noexcept { return c.kind(); }
