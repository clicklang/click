# A C++ class's object state beside memory its field points at

`caller` passes `square` as a `Shape&` with the integer `square.slot` points
at. The object's state is the pointer, which is the object's own memory, so
`caller` knows that `store` left it, and what `store` wrote through it.

```cpp filename=shapes.cpp function=caller profile=normal_only
struct Shape { virtual int get() noexcept = 0; };
struct Square : Shape {
    int* slot;
    int get() noexcept override { return 3; }
};
void store(Shape& shape, int* slot) noexcept {
    *slot = 9;
    int got = shape.get();
}
int caller(Square& square, int* slot) noexcept {
    store(square, slot);
    return slot[0];
}
```

```click
verifying "shapes.cpp";
class Shape {
    function address(this) -> uint64;
}
extern int Shape::get() {
    ensures address(this) == old(address(this));
}
class Square : Shape {
    function address(this) -> uint64 { (this->slot as uint64) }
}
int Square::get() {
}
void store(Shape& shape, int* slot) {
    owns slot[0..1];
    ensures slot[0] == 9;
    ensures address(shape) == old(address(shape));
}
int caller(Square& square, int* slot) {
    owns square;
    owns slot[0..1];
    requires square.slot == slot;
    requires slot[0] == 1;
    requires separate(memory(slot[0..1]), memory(square));
    ensures result == 9;
}
```

```expect
pass
```
