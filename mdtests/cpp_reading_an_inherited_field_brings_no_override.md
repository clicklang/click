# Reading an inherited field brings no C++ override

`caller` reads the field `Square` inherits from its polymorphic base. That
lends the object to no one as a `Shape`, so no call can reach `Square::area`,
and it needs no contract.

```cpp filename=shapes.cpp function=caller profile=normal_only
struct Shape {
    int pad;
    explicit Shape(int p) noexcept : pad(p) {}
    virtual int area(int scale) const noexcept = 0;
};
struct Square : Shape {
    explicit Square(int p) noexcept : Shape(p) {}
    int area(int scale) const noexcept override { return pad + scale; }
};
int caller(int p) noexcept {
    Square sq(p);
    return sq.pad;
}
```

```click
verifying "shapes.cpp";
Shape::Shape(int32 p) {
    owns this->pad;
    ensures this->pad == p;
}
Square::Square(int32 p) {
    owns this->base.pad;
    ensures this->base.pad == p;
}
int caller(int p) {
    ensures result == p;
}
```

```expect
pass
```
