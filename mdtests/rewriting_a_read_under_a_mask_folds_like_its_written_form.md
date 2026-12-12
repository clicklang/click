# Rewriting a read under a mask folds like its written form

A logical read names its version, so `rewrite` substitutes its stored value
into the goal. The rebuilt `(x | 1) & ~1` takes the same constant fold that
lowering gives the written form, `x & ~1`, so a stated equality about the
written form closes the goal.

```c filename=set_mark.c
void set_mark(unsigned long *p) {
    *p = *p | 1;
}
```
```click
import click::integer;
verifying "set_mark.c";
void set_mark(uint64* p) {
    owns *p;
    ensures (*p & ~1u64) == (old(*p) & ~1u64);
} by {
    step_until(function.exit);
    have (*p & ~1u64) == (at(function.entry, *p) & ~1u64) by {
        rewrite(*p, at(function.entry, *p) | 1u64);
        apply(integer::uint64_and_or(at(function.entry, *p), 1u64, ~1u64));
        close();
    }
}
```

```expect
pass
```
