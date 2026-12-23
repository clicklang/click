struct Mid { virtual int area() const noexcept { return 5; } };
int own(const Mid& m) noexcept;
int own(const Mid& m) noexcept { return m.area(); }
