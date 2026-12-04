# a freed range is separated from a resource instance

`free(data)` records the bytes it releases as a raw range. A written
separation of those bytes from a resource instance, `slot(r)`, is typed. The
two name the same bytes, so with the allocation token's separation they prove
the `free`'s footprint separate from `slot(r)`. The memory/memory form is
[`a_cell_beside_a_freed_allocation_is_framed.md`](a_cell_beside_a_freed_allocation_is_framed.md).

```c filename=a_freed_range_is_separated_from_a_resource_instance.c
void dispose_beside(int64* data, int32* r) { free(data); }
```

```click
verifying "a_freed_range_is_separated_from_a_resource_instance.c";

resource cell(p: int64*) {
    owns allocation(p, 8);
    owns p[0..1];
}

resource slot(q: int32*) {
    owns q[0..1];
}

void dispose_beside(int64* data, int32* r) {
    consumes cell(data);
    owns slot(r);
} by {
    unfold(cell(data));
    have separate(memory((data as (uint8*))[0..8]), slot(r));
    have separate(allocation(data, 8), slot(r));
    step();
    have separate(statement(0).footprint, slot(r)) by {
        deduce(
            separate(memory((data as (uint8*))[0..8]), slot(r)),
            separate(allocation(data, 8), slot(r))
        );
    }
    step();
    close();
    close(); close(); close();
}
```

```expect
pass
```
