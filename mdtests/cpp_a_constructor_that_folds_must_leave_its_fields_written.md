# A constructor that folds must leave its fields written

`drop` hands the field back unwritten, so the object is not complete, whatever
the constructor folds afterwards.

```cpp filename=fill.cpp function=f profile=normal_only
void drop(int* p) noexcept { return; }

struct Filler {
    int value;
    Filler(int* out) noexcept;
};

Filler::Filler(int* out) noexcept : value(1) { drop(&this->value); *out = 2; }

void f(int* out) noexcept { Filler filler(out); }
```

```click
verifying "fill.cpp";

resource filled(p: int32*) { owns *p; }

void drop(int* p) {
    consumes p[0..1];
    produces uninitialized(p[0..1]);
}

Filler::Filler(int* out) {
    consumes uninitialized(out[0..1]);
    produces filled(out);
    owns uninitialized(this->value);
} by {
    step_until(function.exit);
    fold(filled(out));
    close();
}

void f(int* out) {
    consumes uninitialized(out[0..1]);
    produces filled(out);
}
```

```expect
fail: constructor must initialize every value field
```
