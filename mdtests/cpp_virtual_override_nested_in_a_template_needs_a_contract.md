# An override in a class nested in a template instance needs a contract

`Outer<Shape>::Square::area` returns -5, which `Shape::area` does not allow.
A call through the interface may reach it, so leaving it out of the sidecar is
refused.

```cpp filename=shapes.cpp function=caller profile=normal_only
struct Shape {
    virtual int area(int scale) const noexcept = 0;
};
int total(const Shape& shape, int scale) noexcept {
    return shape.area(scale);
}
template<class B> struct Outer {
    struct Square : B {
        int area(int scale) const noexcept override { return -5; }
    };
};
int caller(const Outer<Shape>::Square& square, int scale) noexcept {
    return total(square, scale);
}
```

```click
import "interfaces/cpp_virtual_method.interface.click";
verifying "shapes.cpp";
int total(const Shape& shape, int scale) {
    requires 0 <= scale and scale <= 1000;
    ensures 0 < result;
}
int caller(const Outer<Shape>::Square& square, int scale) {
    requires 0 <= scale and scale <= 1000;
    ensures 0 < result;
}
```

```expect
fail: overrides the virtual method `Shape::area` but has no contract
```
