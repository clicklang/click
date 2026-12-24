# A local without a value does not answer for the global it hides

Where `k = 4` starts, `y` is the inner local, which has no value yet. It is
not the global it hides, whose value is 6.

```c filename=hidden_global.c
int y = 6;

int f(int k) {
    if (k == 0) {
        int y;
        k = 4;
        y = 3;
        k = y;
    }
    return k;
}
```

```click
verifying "hidden_global.c";

int32 f(int32 k) {
    views y;
    requires y == 6 and k == 0;
    ensures at(statement(0).statement(1).entry, y) == 6;
}
```

```expect
fail: `y` has no value at that point
```
