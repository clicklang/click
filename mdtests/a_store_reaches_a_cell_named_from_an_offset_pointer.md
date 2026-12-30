# A store reaches a cell named from an offset pointer

With `e == d + 2`, `e[1]` and `d[3]` are one cell, so the store changes it.

```c filename=t.c
int f(int *d, int *e) {
    e[1] = 9;
    return d[3];
}
```

```click
verifying "t.c";

int32 f(int32* d, int32* e) {
    requires e == d + 2;
    consumes d[0..5];
    requires d[3] == 11;
    ensures result == 11;
}
```

```expect
fail: result == 11
```
