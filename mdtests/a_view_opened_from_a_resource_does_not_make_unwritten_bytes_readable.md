# A view opened from a resource does not make unwritten bytes readable

The view is of `*z`, but `y` names the unwritten `*p`.

```c filename=a_view_opened_from_a_resource_does_not_make_unwritten_bytes_readable.c
int f(int *p, int *z, int *y) {
    int r = *y;
    return r;
}
```

```click
resource answer(q: int32*) {
    owns *q;
    fact *q == 42;
}
resource ticket(q: int32*) {
    views answer(q);
}

verifying "a_view_opened_from_a_resource_does_not_make_unwritten_bytes_readable.c";

int32 f(int32* p, int32* z, int32* y) {
    owns uninitialized(*p);
    consumes ticket(z);
    requires y == p;
    ensures result == result;
} by {
    unfold(ticket(z));
    observe(answer(z));
    step_until(function.exit);
    close();
}
```

```expect
fail: read of uninitialized storage
```
