# A view does not show a resource its body holds zero times

Viewing `cells(p, count)` shows the cells it holds. With `count == 0` it holds
none, so opening it gives no view of `cell(p)` to read through.
The control is `a_view_shows_a_resource_its_body_holds_at_least_once.md`.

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
    requires count == 0;
    views cells(p, count);
    ensures 0 == 0;
} by {
    unfold(cells(p, count));
    observe(cell(p));
    step_until(function.exit);
    fold(cells(p, count));
    close();
}
```

```expect
fail: views cell(p)
```
