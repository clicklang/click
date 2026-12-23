# A cell realloc cuts through keeps its leading bytes, not calloc's zeros

The 8-byte store at offset 8 does not fit in the 12-byte block, so its value is
not carried across. Its first four bytes still are, by `realloc`: `r[8]` is 255,
not the zero `calloc` left there.

```c filename=realloc_cutting_a_calloc_cell_does_not_zero_its_leading_bytes.c
struct pair {
    uint64 head;
    uint64 tail;
};

int32 cut_cell() {
    struct pair* p = calloc(1, sizeof(struct pair));
    if (p == 0) {
        return 0;
    }
    p->tail = 18446744073709551615ul;
    uint8* bytes = (uint8*)(void*) p;
    uint8* r = realloc(bytes, 12);
    if (r == 0) {
        free(p);
        return 0;
    }
    uint8 value = r[8];
    free(r);
    return value;
}
```

```click
verifying "realloc_cutting_a_calloc_cell_does_not_zero_its_leading_bytes.c";

int32 cut_cell() {
    ensures result == 0;
}
```

```expect
fail: result == 0
```
