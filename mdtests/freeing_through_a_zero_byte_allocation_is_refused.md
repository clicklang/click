# Freeing through a zero-byte allocation is refused

`allocation(p, 0)` names no heap block, so `p` can point anywhere, here to a
local. Click used to crash here.

```c filename=freeing_through_a_zero_byte_allocation_is_refused.c
void drop(int32* p) {
    free(p);
}

int32 f() {
    int32 x = 3;
    drop(&x);
    return 1;
}
```

```click
verifying "freeing_through_a_zero_byte_allocation_is_refused.c";

void drop(int32* p) {
    consumes allocation(p, 0);
}

int32 f() {
    ensures result == 1;
}
```

```expect
fail: cannot free a pointer that is not a live heap allocation
```
