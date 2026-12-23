# realloc keeps calloc's zeros before a cell it cuts through

The 8-byte store at offset 8 does not fit in the 12-byte block. The bytes before
it were never written, so they still read as zero.

```c filename=realloc_cutting_a_calloc_cell_keeps_the_zeros_before_it.c
struct pair {
    uint64 head;
    uint64 tail;
};

int32 before_cut_cell() {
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
    uint8 value = r[0];
    free(r);
    return value;
}
```

```click
verifying "realloc_cutting_a_calloc_cell_keeps_the_zeros_before_it.c";

int32 before_cut_cell() {
    ensures result == 0;
}
```

```expect
pass
```
