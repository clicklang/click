# An override in a class nested in a template instance is checked

`Outer<Shape>::Square` is a class of the program only through a template
instance. Its `area` is an override that a call through `Shape::area` may
reach, so it is exported and proved like one written outside a template.

```cpp filename=shapes.cpp function=caller profile=normal_only
struct Shape {
    virtual int area(int scale) const noexcept = 0;
};
int total(const Shape& shape, int scale) noexcept {
    return shape.area(scale);
}
template<class B> struct Outer {
    struct Square : B {
        int area(int scale) const noexcept override { return scale + 1; }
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
int Outer<Shape>::Square::area(int scale) const {
    ensures result == scale + 1;
}
int caller(const Outer<Shape>::Square& square, int scale) {
    requires 0 <= scale and scale <= 1000;
    ensures 0 < result;
}
```

```expect
pass
```
