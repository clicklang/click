# A copied field does not equal its neighbour's source

`dst->x` holds the value copied from `src->x`. Following the read of
`src->y` back across the stores does not make it equal `dst->x`, so the
claim is refused rather than closed by the frame search.

```c filename=a_copied_field_is_not_its_neighbours_source.c
struct triple { int32 x; int32 y; int32 z; };

void copy_all(struct triple* dst, const struct triple* src) {
    dst->x = src->x;
    dst->y = src->y;
    dst->z = src->z;
}
```

```click
verifying "a_copied_field_is_not_its_neighbours_source.c";

void copy_all(struct triple* dst, const struct triple* src) {
    owns *dst;
    views *src;
    requires separate(memory(*dst), memory(*src));
    ensures dst->x == src->y;
}
```

```expect
fail: `ensures dst->x == src->y` failed for `7:5 (in copy_all)`
```
