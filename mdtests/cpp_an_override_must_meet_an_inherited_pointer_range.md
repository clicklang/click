# An override must meet the inherited range

The interface promises a one, and this override stores a two, so its body is
refused.

```cpp filename=store.cpp function=f profile=normal_only
struct Store {
    virtual void put(int* p) noexcept = 0;
};
struct One final : Store {
    void put(int* p) noexcept override { *p = 2; }
};

int f(One& store) noexcept {
    int x;
    store.put(&x);
    return x;
}
```

```click
verifying "store.cpp";

extern void Store::put(int* p) {
    consumes uninitialized(p[0..1]);
    produces p[0..1];
    ensures p[0] == 1;
}

void One::put(int* p) { }

int f(One& store) {
    ensures result == 1;
}
```

```expect
fail: p[0] == 1
```
