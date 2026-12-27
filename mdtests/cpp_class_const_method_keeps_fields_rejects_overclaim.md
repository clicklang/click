# A C++ class's const method keeps fields, not claims beyond them

After `sq.area(scale)` the destructor writes the side, 3, to `out`, so a
caller claiming `out` ends as 4 is refused.

```cpp filename=shapes.cpp function=caller profile=normal_only
struct Shape {
    virtual ~Shape() = default;
    virtual int area(int scale) const noexcept = 0;
};
struct Square : Shape {
    int* log;
    int side;
    explicit Square(int& out, int s) noexcept : log(&out), side(s) {}
    ~Square() noexcept override { *log = side; }
    int area(int scale) const noexcept override { return side + scale; }
};
int caller(int& out, int scale) noexcept {
    Square sq(out, 3);
    return sq.area(scale);
}
```

```click
verifying "shapes.cpp";
// Match the imported object's logical footprint, without hard-coding its size.
resource Whole(p: Square*) {
    owns uninitialized((p as (int32 *))[0..((sizeof(Square) as int32) / (sizeof(int32) as int32))]);
}
class Shape {
    function size(this) -> int32;
}
extern int Shape::area(int scale) const {
    requires 0 <= scale and scale <= 100;
    requires 0 <= size(this) and size(this) <= 100;
    ensures to_integer(result) == to_integer(size(this) + scale);
}
class Square : Shape {
    function size(this) -> int32 { this->side }
}
Square::Square(int32& out, int32 s) {
    owns this->log;
    owns this->side;
    ensures this->log == &out;
    ensures this->side == s;
}
Square::~Square() {
    owns this->log;
    owns this->side;
    owns this->log[0..1];
    ensures this->log == old(this->log);
    ensures this->side == old(this->side);
    ensures this->log[0] == old(this->side);
}
int Square::area(int scale) const {
}
int caller(int32& out, int scale) {
    owns out;
    requires 0 <= scale and scale <= 100;
    ensures to_integer(result) == to_integer(3 + scale);
    ensures out == 4;
} by {
    step();
    step();
    fold(Whole(sq));
    unfold(Whole(sq));
}
```

```expect
fail: `ensures out == 4` failed for `cpp_class_const_method_keeps_fields_rejects_overclaim.md:61:5 (in caller)`
```
