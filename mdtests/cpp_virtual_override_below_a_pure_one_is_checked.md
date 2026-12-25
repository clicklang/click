# An override below a pure redeclaration is checked against the method above it

`Solid::area` has no contract. `Cube::area` returns `scale`, which
`Shape::area` does not allow.

```cpp filename=shapes.cpp function=caller profile=normal_only
struct Shape {
    virtual int area(int scale) const noexcept = 0;
};
struct Solid : Shape {
    int area(int scale) const noexcept override = 0;
};
struct Cube : Solid {
    int area(int scale) const noexcept override { return scale; }
};
int total(const Shape& shape, int scale) noexcept {
    return shape.area(scale);
}
int caller(const Cube& cube, int scale) noexcept {
    return total(cube, scale);
}
```

```click
import "interfaces/cpp_virtual_method.interface.click";
verifying "shapes.cpp";
int Cube::area(int scale) const {
    requires 0 <= scale and scale <= 1000;
    ensures result == scale;
}
int total(const Shape& shape, int scale) {
    requires 0 <= scale and scale <= 1000;
    ensures scale < result;
}
int caller(const Cube& cube, int scale) {
    requires 0 <= scale and scale <= 1000;
    ensures scale < result;
}
```

```expect
fail: `ensures scale < result and result <= 2000` failed
```
