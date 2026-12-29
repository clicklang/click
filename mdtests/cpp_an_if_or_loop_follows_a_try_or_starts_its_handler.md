# An `if` or a loop follows a `try` or starts its handler

No statement runs between the end of the `try` body and the `if` that starts the
handler, or the one after the `try`. A throw reaches the first of these, and a
body that finishes reaches the second.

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
    try { h(0); } catch (int e) { y = 0; }
    while (y < 4) { y = y + 1; }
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
    ensures c == 0 implies result == 5;
    ensures c != 0 implies result == 4;
}
```

```expect
pass
```
