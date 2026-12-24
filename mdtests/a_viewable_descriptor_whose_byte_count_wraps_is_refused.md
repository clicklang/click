# A viewable descriptor whose byte count wraps is refused

`2^62` elements of four bytes are `2^64` bytes, which is `0` in 64 bits. Read
as a byte count alone, the range would be empty and viewable for any pointer,
and `viewable_offset_nonnull` would then prove every pointer non-null.
`viewable(memory(p[a..b]))` owes a valid span, as `viewable(p[a..b])` does. The
program returns 1 from `zero`.

```c filename=descriptor_span.c
int is_null(int *p) { if (p == 0) return 1; return 0; }
int zero(void) { return is_null(0); }
```

```click
import click::separation;
verifying "descriptor_span.c";

theorem nonnull(p: int32*) {
    ensures p != 0 by {
        apply(click::separation::viewable_offset_nonnull(p, 0u64, 4611686018427387904u64, 0u64));
        close();
    }
}

int32 is_null(int32* p) {
    ensures result == 0;
} by {
    apply(nonnull(p));
    step_until(function.exit);
    close();
}

int32 zero() {
    ensures result == 0;
}
```

```expect
fail: could not lower theorem `click::separation::viewable_offset_nonnull
```
