# A statement may repeat in a `try`, its handler and after it

`y = y + 1;` ends the `try` body, starts the handler and follows the `try`. The
proof tells them apart by where the path is, not by how they are written.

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
    ensures c == 0 implies result == 2;
    ensures c != 0 implies result == 3;
}
```

```expect
pass
```
