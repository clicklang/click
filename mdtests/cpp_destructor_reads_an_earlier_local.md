# A C++ destructor reads a local declared before its object

`x` outlives `guard`, so the destructor may read it. The locals declared after
`guard` end before its destructor runs, whether or not they were initialized.

```cpp filename=order.cpp function=probe profile=normal_only
struct Guard {
    int* source;
    int* out;
    explicit Guard(int* target) noexcept : source(target), out(target) {}
    ~Guard() noexcept { *out = *source; }
};
int probe(int& r) noexcept {
    int x = 41;
    Guard guard(&r);
    guard.source = &x;
    int unset;
    const int one = 1;
    int* p = &x;
    int& alias = x;
    *p = alias + one;
    return one;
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
    ensures r == 42;
    ensures result == 1;
}
```

```expect
pass
```
