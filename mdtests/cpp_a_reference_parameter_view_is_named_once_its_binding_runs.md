# A C++ reference parameter's view is named once its binding runs

`call(reset, 0).parameter(shape)` names the view the call's binding of
`shape` produces. Before the proof has stepped across that binding, there is
no view, and the spelling is refused with the call and parameter it names.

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
    have call(reset, 0).parameter(shape).size == 0;
}
```

```expect
fail: binds no view for reference parameter `shape`
```
