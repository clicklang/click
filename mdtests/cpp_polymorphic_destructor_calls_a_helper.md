# A C++ abstract class's destructor calls a helper that reaches no pure method

`~Shape` runs after `Square`'s part of the object is gone. It calls `last`,
which calls `Shape`'s own virtual `kind` and never the pure `area`, so every
call has a body to run.

```cpp filename=shapes.cpp function=caller profile=normal_only
struct Shape {
    int* log;
    explicit Shape(int& out) noexcept : log(&out) {}
    virtual ~Shape() noexcept { int got = last(); *log = got; }
    int last() const noexcept { return kind(); }
    virtual int kind() const noexcept { return 4; }
    virtual int area(int scale) const noexcept = 0;
};
struct Square : Shape {
    explicit Square(int& out) noexcept : Shape(out) {}
    ~Square() noexcept override {}
    int area(int scale) const noexcept override { return scale; }
};
int caller(int& out) noexcept {
    Square sq(out);
    return 0;
}
```

```click
verifying "shapes.cpp";
int Shape::kind() const { ensures 0 < result; }
int Shape::last() const { ensures 0 < result; }
Shape::Shape(int32& out) {
    owns this->log;
    ensures this->log == &out;
}
Shape::~Shape() {
    owns this->log;
    owns this->log[0..1];
    ensures this->log == old(this->log);
    ensures 0 < this->log[0];
}
Square::Square(int32& out) {
    owns this->base.log;
    ensures this->base.log == &out;
}
Square::~Square() {
    owns this->base.log;
    owns this->base.log[0..1];
    ensures this->base.log == old(this->base.log);
    ensures 0 < this->base.log[0];
}
int caller(int32& out) {
    owns out;
    ensures 0 < out;
}
```

```expect
pass
```
