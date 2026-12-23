struct Shape {
    int* log;
    explicit Shape(int& out) noexcept : log(&out) {}
    int helper() const noexcept { return area(3); }
    virtual ~Shape() noexcept { int got = helper(); *log = got; }
    virtual int area(int scale) const noexcept = 0;
};
struct Square : Shape {
    explicit Square(int& out) noexcept : Shape(out) {}
    ~Square() noexcept override {}
    int area(int scale) const noexcept override { return 1; }
};
int caller(int& out) noexcept { Square sq(out); return 0; }
