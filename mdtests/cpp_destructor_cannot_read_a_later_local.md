# A C++ destructor cannot read a local declared after its object

Automatic objects end in reverse order of construction ([stmt.dcl]), so `x`
is gone when `guard`'s destructor runs and reads it. Clang at `-O2` gives `x`'s
stack slot to another object by then.

```cpp filename=order.cpp function=probe profile=normal_only
struct Guard {
    int* source;
    int* out;
    explicit Guard(int* target) noexcept : source(target), out(target) {}
    ~Guard() noexcept { *out = *source; }
};
int probe(int& r) noexcept {
    Guard guard(&r);
    int x = 41;
    guard.source = &x;
    return 0;
}
```

```click
verifying "order.cpp";
Guard::Guard(int32* target) {
    owns *this;
    ensures this->source == target;
    ensures this->out == target;
}
Guard::~Guard() {
    owns *this;
    owns this->out[0..1];
    views this->source[0..1];
    ensures this->out == old(this->out);
    ensures this->out[0] == old(this->source[0]);
}
int32 probe(int32& r) {
    owns r;
    ensures r == 41;
}
```

```expect
fail: cannot supply `views x[0..1]` at this call
```
