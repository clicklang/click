struct Mid { virtual int area() const noexcept { return 5; } };
int own(const Mid& m) noexcept;
int own(const Mid& m) noexcept { return m.area(); }
struct Leaf : Mid { int area() const noexcept override { return 3; } };
int user(const Leaf& l) noexcept { return own(l); }
