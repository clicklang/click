# a precondition guarded by a false literal comparison leaves nothing to prove

`compare` requires `left` to be non-null when the count is zero. The caller
passes `2`, and `2 == 0u64` is false on its face, so the call step leaves only
the quantified requirement open and a plain `by` proves it.

```c filename=a_literal_false_guard_leaves_no_call_obligation.c
int32 compare(const uint8 left[], const uint8 right[], uint64 bytes);
int32 compare_self(uint8 bytes[]) {
    return compare(bytes, bytes, 2);
}
```

```click
verifying "a_literal_false_guard_leaves_no_call_obligation.c";

extern int32 compare(const uint8 left[], const uint8 right[], uint64 bytes) {
    requires bytes == 0u64 implies left != 0;
    views left[0..bytes];
    views right[0..bytes];
    requires forall (k: uint64) { k < bytes implies defined(left[k]) and defined(right[k]) };
}

int32 compare_self(uint8 bytes[]) {
    views bytes[0..2];
    ensures 1 == 1 by {
        step() by {
            enumerate();
        }
        step();
        close();
    }
}
```

```expect
pass
```
