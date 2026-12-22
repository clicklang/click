# Pointer subtraction preserves separate advances from a loaded base

The generated `same_allocation` requirement must spell `(b->content + i) + 3`.
Adding three inside the integer index would change the operation and its
overflow conditions. Both index widths must survive raising and lowering.

```c filename=advance.c
struct buffer { const unsigned char *content; unsigned long offset; };

void advance_wide(struct buffer *b, unsigned long i) {
    b->offset = (unsigned long)(b->content + i + 3 - b->content);
}

void advance_narrow(struct buffer *b, int i) {
    b->offset = (unsigned long)(b->content + i + 3 - b->content);
}
```

```click
verifying "advance.c";
import click::separation;

void advance_wide(struct buffer* b, uint64 i) {
    owns b->offset;
    views b->content;
    requires i < 5u64;
    views b->content[0u64..8u64];
} by {
    have viewable(memory(b->content[0u64..8u64])) by { observe(b->content[0u64..8u64]); }
    apply(separation::viewable_offset_nonnull(b->content, 0u64, 8u64, 0u64));
    step_until(function.exit);
}

void advance_narrow(struct buffer* b, int32 i) {
    owns b->offset;
    views b->content;
    requires 0 <= i and i < 5;
    views b->content[0u64..8u64];
} by {
    have viewable(memory(b->content[0u64..8u64])) by { observe(b->content[0u64..8u64]); }
    apply(separation::viewable_offset_nonnull(b->content, 0u64, 8u64, 0u64));
    step_until(function.exit);
}
```

```expect
pass
```
