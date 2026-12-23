template<class T> class Cell { T value; public: int spin(Cell<int>& other) noexcept { return other.spin(other); } };
int pick(Cell<long>& a, Cell<int>& b) noexcept { return a.spin(b); }
