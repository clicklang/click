# A virtual call through a returned reference to a live object

`same` returns the reference it is given. The local `square` is live, so the
reference `caller` binds to it can be called through.

```cpp filename=shapes.cpp function=caller profile=normal_only
struct Shape {
    virtual int area(int scale) const noexcept = 0;
};
struct Square : Shape {
    int side;
    explicit Square(int s) noexcept : side(s) {}
    int area(int scale) const noexcept override { return scale + 1; }
};
const Shape& same(const Shape& shape) noexcept { return shape; }
int caller() noexcept {
    Square square(3);
    const Shape& shape = same(square);
    return shape.area(1);
}
```

```click
import "interfaces/cpp_virtual_method.interface.click";
verifying "shapes.cpp";
Square::Square(int s) {
    owns this->side;
    ensures this->side == s;
}
int Square::area(int scale) const {
    ensures result == scale + 1;
}
const Shape& same(const Shape& shape) {
    ensures &result == &shape;
}
int caller() {
    ensures 1 < result;
}
```

```expect
pass
```
