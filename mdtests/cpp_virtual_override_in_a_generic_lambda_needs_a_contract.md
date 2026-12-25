# An override in a class local to a generic lambda needs a contract

The lambda called at `Square` declares a class that overrides `area` to return
-5. No template declaration in the source names that class, and a call through
`Shape::area` still reaches it.

```cpp filename=shapes.cpp function=caller profile=normal_only
struct Shape {
    virtual int area(int scale) const noexcept = 0;
};
int total(const Shape& shape, int scale) noexcept {
    return shape.area(scale);
}
struct Square : Shape {
    int area(int scale) const noexcept override { return scale + 1; }
};
inline auto measure = [](auto base, int scale) noexcept {
    struct Bad : decltype(base) {
        int area(int scale) const noexcept override { return -5; }
    };
    Bad bad;
    return total(bad, scale);
};
int measured(int scale) noexcept { return measure(Square{}, scale); }
int caller(const Shape& shape, int scale) noexcept {
    return total(shape, scale);
}
```

```click
import "interfaces/cpp_virtual_method.interface.click";
verifying "shapes.cpp";
int total(const Shape& shape, int scale) {
    requires 0 <= scale and scale <= 1000;
    ensures 0 < result;
}
int Square::area(int scale) const {
    ensures result == scale + 1;
}
int caller(const Shape& shape, int scale) {
    requires 0 <= scale and scale <= 1000;
    ensures 0 < result;
}
```

```expect
fail: overrides the virtual method `Square::area` but has no contract
```
