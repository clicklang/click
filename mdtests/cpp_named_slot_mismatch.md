# A named C++ argument still requires the same sidecar name

```cpp filename=slots.cpp function=use profile=normal_only
int middle(int, int value, int) noexcept {
    return value;
}

int use(int x, int y) noexcept {
    return middle(x, y, x);
}
```

```click
verifying "slots.cpp";

int middle(int first, int wrong, int last) {
    ensures result == wrong;
}

int use(int x, int y) {
    ensures result == y;
}
```

```expect
fail: signature mismatch for `middle` parameter 2
```
