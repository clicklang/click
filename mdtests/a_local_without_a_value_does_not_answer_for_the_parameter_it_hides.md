# A local without a value does not answer for the parameter it hides

Where `k = 4` starts, `y` is the inner local, which has no value yet. It is
not the parameter it hides, whose value is 6.

```c filename=hidden_parameter.c
int f(int y, int k) {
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
verifying "hidden_parameter.c";

int32 f(int32 y, int32 k) {
    requires y == 6 and k == 0;
    ensures at(statement(0).statement(1).entry, y) == 6;
}
```

```expect
fail: `y` has no value at that point
```
