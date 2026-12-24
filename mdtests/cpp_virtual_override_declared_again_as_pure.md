# A class may declare an inherited virtual method again as pure

`Solid::area` has no body to verify, so it needs no contract. `Cube::area`
answers to `Shape::area`, the method above it.

```cpp filename=shapes.cpp function=caller profile=normal_only
struct Shape {
    virtual int area(int scale) const noexcept = 0;
};
struct Solid : Shape {
    int area(int scale) const noexcept override = 0;
};
struct Cube : Solid {
    int area(int scale) const noexcept override { return scale + 1; }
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
    ensures result == scale + 1;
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
pass
```
