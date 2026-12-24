# An earlier point does not see a local that hides the global later

Before the block, `y` is the global, which is 6. The local `y` the block
declares later is 3, and does not answer for it.

```c filename=hidden_global.c
int y = 6;

int f(int k) {
    int *p;
    p = &y;
    k = 1;
    if (k == 1) {
        int y;
        y = 3;
        k = 4;
        return k;
    }
    return 0;
}
```

```click
verifying "hidden_global.c";

int32 f(int32 k) {
    views y;
    requires y == 6;
    ensures result == 4;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    have at(statement(2).entry, y) == 3 by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `at(statement(2).entry, y) == 3`
```
