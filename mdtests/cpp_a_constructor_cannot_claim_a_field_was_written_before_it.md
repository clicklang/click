# A constructor cannot claim that a field was written before it

`Pair`'s constructor owns its fields, but it starts with them unwritten. Only
its own initializers write them, so nothing says `y` was defined at entry.

```cpp filename=ctor_entry.cpp function=caller profile=normal_only
struct Pair {
    int x;
    int y;
    explicit Pair(int v) noexcept : x(v), y(v) {}
};
int caller() noexcept { Pair pair(3); return pair.y; }
```

```click
verifying "ctor_entry.cpp";
Pair::Pair(int32 v) {
    owns this->x;
    owns this->y;
    ensures this->y == v;
    ensures defined(old(this->y));
}
int32 caller() { ensures result == 3; }
```

```expect
fail: `ensures defined(old(this->y))` failed
```
