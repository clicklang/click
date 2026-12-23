# A C++ class's object state reads only the object's memory

`caller` passes `square` as a `Shape&`, which takes the memory of `square` and
nothing else. `size` reads the integer `square.slot` points at, which `caller`
still owns and hands to the same call, so `store` changes it while the object
keeps its state. Reading it as the object's state would prove that `caller`
returns 1, and `0 == 1`; it returns 9.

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
    function size(this) -> int32;
    function address(this) -> uint64;
}
extern int Shape::get() {
    ensures size(this) == old(size(this));
    ensures address(this) == old(address(this));
}
class Square : Shape {
    function size(this) -> int32 { this->slot[0] }
    function address(this) -> uint64 { (this->slot as uint64) }
}
int Square::get() {
}
void store(Shape& shape, int* slot) {
    owns slot[0..1];
    ensures slot[0] == 9;
    ensures size(shape) == old(size(shape));
    ensures address(shape) == old(address(shape));
}
int caller(Square& square, int* slot) {
    owns square;
    owns slot[0..1];
    requires square.slot == slot;
    requires slot[0] == 1;
    requires separate(memory(slot[0..1]), memory(square));
    ensures result == 1;
}
```

```expect
fail: resource `state of Square as Shape` fact reads `object->slot[0]`
```
