template<class T> class Cell { T value; public: int spin(Cell<int>& other) noexcept { return 3; } };
int pick(Cell<long>& a, Cell<int>& b) noexcept { return a.spin(b); }
