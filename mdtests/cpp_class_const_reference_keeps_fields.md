# A C++ class passed as a const base reference keeps every field

`total` takes `const Shape&`, so the importer's `const` pack lends `sq`'s
memory, joined from its vtable-pointer bytes and fields, to a resource it
produces beside the `Shape` object, and the `const` unpack releases it.
Nothing can change the memory meanwhile, so the caller keeps every field:
the destructor still finds `log` pointing at `out`.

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
int total(const Shape& shape, int scale) noexcept {
    return shape.area(scale);
}
int caller(int& out, int scale) noexcept {
    Square sq(out, 3);
    return total(sq, scale);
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
int total(const Shape& shape, int scale) {
    requires 0 <= scale and scale <= 100;
    requires 0 <= size(shape) and size(shape) <= 100;
    ensures to_integer(result) == to_integer(size(shape) + scale);
}
int caller(int32& out, int scale) {
    owns out;
    requires 0 <= scale and scale <= 100;
    ensures to_integer(result) == to_integer(3 + scale);
    ensures out == 3;
} by {
    step();
    step();
    fold(Whole(sq));
    unfold(Whole(sq));
    step_until(call(total, 0).argument(0).binding.entry);
    let { object_resource(): packed } = step(call(total, 0).argument(0).binding);
}
```

```expect
pass
```
