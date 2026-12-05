# A copied field's equality closes across the stores after it

`ensures dst->x == src->x` names one field of a field-by-field copy. Two
more stores follow the copy of `x`, and the separation of `*dst` from `*src`
keeps both away from `src->x`. As for a whole-struct `*dst == *src`, the
implicit tail follows the read back across each store with a preserve step,
so the single field's claim closes on its own.

```c filename=a_copied_field_equality_closes_across_later_stores.c
struct triple { int32 x; int32 y; int32 z; };

void copy_all(struct triple* dst, const struct triple* src) {
    dst->x = src->x;
    dst->y = src->y;
    dst->z = src->z;
}
```

```click
verifying "a_copied_field_equality_closes_across_later_stores.c";

void copy_all(struct triple* dst, const struct triple* src) {
    owns *dst;
    views *src;
    requires separate(memory(*dst), memory(*src));
    ensures dst->x == src->x;
}
```

```expect
pass
```
