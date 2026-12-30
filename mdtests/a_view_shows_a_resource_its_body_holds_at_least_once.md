# A view shows a resource its body holds at least once

With `1 <= count`, a view of `cells(p, count)` shows a `cell(p)`, and through it
the memory at `p`.

```c filename=t.c
int first(int *p, int count) {
    return *p;
}
```

```click
verifying "t.c";
resource cell(p: int32*) {
    owns *p;
}
resource cells(p: int32*, count: int32) {
    fact 0 <= count;
    owns count of cell(p);
}
int32 first(int32* p, int32 count) {
    requires 1 <= count;
    views cells(p, count);
    ensures 0 == 0;
} by {
    observe(cells(p, count));
    observe(cell(p));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
