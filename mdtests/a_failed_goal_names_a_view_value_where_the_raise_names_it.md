# A failed goal names a view's value where the raise names it

`caller` claims the size `reset` leaves in the view it binds as `shape` is
one more than it is. The view is gone after the call, so the refused
goal spells the value at the point that made it, as the proof could write
it, not as `<unnamed A>`.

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
        == to_integer(half) + to_integer(half) + 1 by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: goal: to_integer(at(region(1).exit, call(reset, 0).parameter(shape).size)) == to_integer(half) + to_integer(half) + 1
```
