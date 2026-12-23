# A virtual call through a reference returned from a parameter

`caller` gets its own parameter back from `same`. Its contract states that the
parameter is live, which the binding of `shape` needs.

```cpp filename=shapes.cpp function=caller profile=normal_only
struct Shape {
    virtual int area(int scale) const noexcept = 0;
};
struct Square : Shape {
    int side;
    int area(int scale) const noexcept override { return scale + 1; }
};
const Shape& same(const Shape& shape) noexcept { return shape; }
int caller(const Shape& given) noexcept {
    const Shape& shape = same(given);
    return shape.area(1);
}
```

```click
import "interfaces/cpp_virtual_method.interface.click";
verifying "shapes.cpp";
int Square::area(int scale) const {
    ensures result == scale + 1;
}
const Shape& same(const Shape& shape) {
    ensures &result == &shape;
}
int caller(const Shape& given) {
    requires viewable(memory(given));
    ensures 1 < result;
}
```

```expect
pass
```
