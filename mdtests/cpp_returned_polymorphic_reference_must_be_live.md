# A virtual call needs a live object behind a returned reference

`gone` returns a reference to its own local. The contract of `Shape::area` reads
nothing of the object, but the call reads its vtable pointer, so binding `shape`
to that reference is refused.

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
const Shape& gone() noexcept {
    Square square(3);
    return same(square);
}
int caller() noexcept {
    const Shape& shape = gone();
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
const Shape& gone() {
    ensures true;
}
int caller() {
    ensures 1 < result;
}
```

```expect
fail: viewable((&shape)[0..1])
```
