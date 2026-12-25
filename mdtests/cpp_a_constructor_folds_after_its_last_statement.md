# A constructor folds a resource after its last statement

The fold leaves the object the constructor built as it is.

```cpp filename=fill.cpp function=f profile=normal_only
struct Filler {
    int value;
    Filler(int* out) noexcept;
};

Filler::Filler(int* out) noexcept : value(1) { *out = 2; }

int f(int* out) noexcept {
    Filler filler(out);
    return filler.value;
}
```

```click
verifying "fill.cpp";

resource filled(p: int32*) { owns *p; }

Filler::Filler(int* out) {
    consumes uninitialized(out[0..1]);
    produces filled(out);
    owns this->value;
    ensures this->value == 1;
} by {
    step_until(function.exit);
    fold(filled(out));
    close();
}

int f(int* out) {
    consumes uninitialized(out[0..1]);
    produces filled(out);
    ensures result == 1;
}
```

```expect
pass
```
