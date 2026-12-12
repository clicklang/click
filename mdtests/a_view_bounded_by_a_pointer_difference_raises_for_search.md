# A view bounded by a pointer difference raises for implicit search

A view whose length is the distance between two pointer parameters,
`p[0u64..(e - p) as uint64]`, lowers its bound to the difference of the
parameters' `int32` element coordinates. Those coordinates have no names of
their own, so the bound once had no Surface form. A write that needed its
separation from the view then stopped with "Click could not express the
requirement for implicit proof search", where the same view with a constant
length verified. The raise now names the difference as `e - p`, which lowers
back to the same term.

```c filename=a_view_bounded_by_a_pointer_difference_raises_for_search.c
void put(const unsigned char * const p, const unsigned char * const e, unsigned char **out)
{
    (*out)[1] = p[0];
}
```

```click
verifying "a_view_bounded_by_a_pointer_difference_raises_for_search.c";

void put(const uint8 * const p, const uint8 * const e, uint8 ** out) {
    requires same_allocation(p, e);
    requires 6i64 <= e - p;
    views p[0u64..(e - p) as uint64];
    owns out[0..1];
    owns out[0][0..4];
} by {
    step();
}
```

```expect
pass
```
