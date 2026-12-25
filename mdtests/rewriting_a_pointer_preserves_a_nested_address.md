# Rewriting a pointer keeps a separate masked address intact

The first rewrite changes only the second conjunct. The first conjunct
still contains the mask of the local pointer, including the read through
an integer-derived address that produced the pointer. The second rewrite
must find that exact mask.

```c filename=tag.c
void clear(unsigned long *expected, unsigned long word) {
    unsigned long *parent = (unsigned long *)*(unsigned long *)word;
}
```

```click
verifying "tag.c";
void clear(uint64* expected, uint64 word) {
    views *(word as (uint64*));
    requires (*(word as (uint64*)) as (uint64*)) == expected;
    requires (address(expected) & 1u64) == 0u64;
    ensures (address(expected) & 1u64) == 0u64;
} by {
    step();
    step();
    have (address(parent) & 1u64) == 0u64 and parent == expected by {
        rewrite(expected, parent);
        rewrite((address(parent) & 1u64), 0u64);
        close();
    }
}
```

```expect
pass
```
