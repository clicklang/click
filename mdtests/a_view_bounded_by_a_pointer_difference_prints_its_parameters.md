# A view bounded by a pointer difference prints its parameters

A failed goal about a view whose length is `(e - p) as uint64` printed the
bound as `((… as int64) - (… as int64)) as uint64`: the range printer spelled
the parameters' unnamed element coordinates. It now spells their difference
as the C subtraction of the parameters, as a distance outside a range already
printed.

```c filename=a_view_bounded_by_a_pointer_difference_prints_its_parameters.c
void put(const unsigned char * const p, const unsigned char * const e, unsigned char **out)
{
    (*out)[1] = p[0];
}
```

```click
verifying "a_view_bounded_by_a_pointer_difference_prints_its_parameters.c";

void put(const uint8 * const p, const uint8 * const e, uint8 ** out) {
    requires same_allocation(p, e);
    requires 6i64 <= e - p;
    views p[0u64..(e - p) as uint64];
    owns out[0..1];
    owns out[0][0..4];
} by {
    have separate(memory(p[0u64..(e - p) as uint64]), memory(out[0][0..1])) and 1 == 2 by { close(); }
}
```

```expect
fail: goal: separate(memory(p[0u64..((e - p) as uint64)]), memory(out[0][0..1])) and 1 == 2
```
