# A view does not place a pointer in memory its body holds zero times

`p + 1` needs memory at `p`. A view of `cells(p, count)` shows none unless
`count` is known to be positive.
The control is `a_view_shows_a_resource_its_body_holds_at_least_once.md`.

```c filename=t.c
int first(int *p, int count) {
    int *next = p + 1;
    return next == p;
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
    requires 0 <= count;
    views cells(p, count);
    ensures 0 == 0;
}
```

```expect
fail: pointer arithmetic
```
