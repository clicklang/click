# A view opened from a resource is read beside unwritten bytes

Unfolding `ticket(z)` gives a view of `*z`. Its lender is outside `f`, so the
cell is not the unwritten `*p`, and `y` may name it.

```c filename=a_view_opened_from_a_resource_is_read_beside_unwritten_bytes.c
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

verifying "a_view_opened_from_a_resource_is_read_beside_unwritten_bytes.c";

int32 f(int32* p, int32* z, int32* y) {
    owns uninitialized(*p);
    consumes ticket(z);
    requires y == z;
    ensures result == result;
} by {
    unfold(ticket(z));
    observe(answer(z));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
