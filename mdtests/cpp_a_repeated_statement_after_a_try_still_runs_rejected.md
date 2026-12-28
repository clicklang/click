# A repeated statement after a `try` still runs

The handler adds 2 and the statement after the `try` adds 1, although all three
are written alike. When `h` throws, `f` returns 3.

```cpp filename=f.cpp function=f profile=scalar_int32
int h(int t) { if (t != 0) { throw 7; } return 0; }

int f(int c) {
    int y = 0;
    try {
        h(c);
        y = y + 1;
    } catch (int e) {
        y = y + 1;
        y = y + 1;
    }
    y = y + 1;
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
    ensures c != 0 implies result == 2;
}
```

```expect
fail: c != 0 implies result == 2
```
