# An `if` after a `try` does not skip the handler

When `h` throws, the handler sets `y` to 3 or 4 before the `if` after the `try`
is reached, so `f` does not return 0.

```cpp filename=f.cpp function=f profile=scalar_int32
int h(int t) { if (t != 0) { throw 7; } return 0; }

int f(int c) {
    int y = 0;
    try {
        h(c);
        y = 2;
    } catch (int e) {
        if (c == 7) { y = 3; } else { y = 4; }
    }
    if (y == 2) { y = 5; }
    return y;
}
```

```click
verifying "f.cpp";

int32 h(int32 t) throws int32 {
    ensures t == 0;
    exceptional ensures t != 0;
}

int32 f(int32 c) {
    ensures c != 0 implies result == 0;
}
```

```expect
fail: c != 0 implies result == 0
```
