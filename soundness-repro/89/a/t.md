# case

```cpp filename=t.cpp function=caller profile=normal_only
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
```

```click
verifying "t.cpp";
extern int Shape::area(int scale) const { ensures 0 < result; }
Shape::Shape(int& out) { owns this->log; ensures this->log == &out; }
Shape::~Shape() { owns this->log; owns this->log[0..1]; ensures this->log == old(this->log); ensures 0 < this->log[0]; }
int Shape::helper() const { ensures 0 < result; }
Square::Square(int& out) { owns this->base.log; ensures this->base.log == &out; }
Square::~Square() { owns this->base.log; owns this->base.log[0..1]; ensures this->base.log == old(this->base.log); ensures 0 < this->base.log[0]; }
int Square::area(int scale) const { ensures 0 < result; }
int caller(int& out) { owns out; ensures 0 < out; }
```

```expect
pass
```
