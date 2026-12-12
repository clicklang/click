# A C++ reference parameter names the view its call binds

Passing a `Square` to a `Shape&` parameter binds a view of the object as a
`Shape` for the call. No binder of the caller's proof names that view: the
call names it by the parameter it binds, `call(reset, 0).parameter(shape)`,
and its model field `size` is read where the view is held, at the binding's
exit or the call's exit.

```cpp filename=shapes.cpp function=caller profile=normal_only
struct Shape {
    virtual void set(int half) noexcept = 0;
};
struct Square : Shape {
    int side;
    void set(int half) noexcept override { side = half + half; }
};
void reset(Shape& shape, int half) noexcept {
    shape.set(half);
}
int caller(Square& square, int half) noexcept {
    reset(square, half);
    return square.side;
}
```

```click
verifying "shapes.cpp";
class Shape {
    function size(this) -> int32;
}
extern void Shape::set(int half) {
    requires 0 <= half and half <= 50;
    ensures size(this) == half + half;
}
class Square : Shape {
    function size(this) -> int32 { this->side }
}
void Square::set(int half) {
}
void reset(Shape& shape, int half) {
    requires 0 <= half and half <= 50;
    ensures size(shape) == half + half;
}
int caller(Square& square, int half) {
    owns square;
    requires 0 <= half and half <= 50;
    ensures result == half + half;
} by {
    step();
    have at(call(reset, 0).argument(0).binding.exit, call(reset, 0).parameter(shape).size)
        == at(call(reset, 0).argument(0).binding.entry, square.side) by close();
    step();
    have to_integer(at(call(reset, 0).exit, call(reset, 0).parameter(shape).size))
        == to_integer(half) + to_integer(half) by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
