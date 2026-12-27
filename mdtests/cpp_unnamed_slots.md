# Unnamed C++ arguments retain distinct positions around a named one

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

int middle(int first, int value, int last) {
    ensures result == value;
}

int use(int x, int y) {
    ensures result == y;
}
```

```expect
pass
```
