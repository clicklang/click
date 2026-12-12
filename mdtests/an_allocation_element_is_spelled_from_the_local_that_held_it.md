# An address inside an allocation is spelled from the local that held it

After `free(p)` no local holds the allocation, but `p` held it at recorded
points. The refusal's goal names the value read by what a local held at a
recorded point: the element is read at the point the byte store left it,
written by the statement that point ends, through the local `p` that held
the allocation, `at(statement(3).exit, p[k])`, rather than a report-local
`<pointer A>` placeholder.

```c filename=an_allocation_element_is_spelled_from_the_local_that_held_it.c
int32 f(int32 k) {
    int32* p = calloc(4, sizeof(int32));
    if (p == 0) { return 0; }
    uint8* b = (uint8*)(void*) p;
    b[5] = 9;
    int32 r = p[k];
    free(p);
    return r;
}
```

```click
verifying "an_allocation_element_is_spelled_from_the_local_that_held_it.c";

int32 f(int32 k) {
    requires 0 <= k;
    requires k < 4;
    ensures result == 0;
}
```

```expect
fail: goal: at(statement(3).exit, p[k]) == 0
```
