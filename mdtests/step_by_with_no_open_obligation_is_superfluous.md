# a step's plain `by` with no open obligation is refused as superfluous

The `return` step after the call has no obligation its fast path leaves open,
so a `by` on it is refused rather than kept as a stale proof.

```c filename=step_by_with_no_open_obligation_is_superfluous.c
int32 compare(const uint8 left[], const uint8 right[], uint64 bytes);
int32 compare_self(uint8 bytes[]) {
    return compare(bytes, bytes, 2);
}
```

```click
verifying "step_by_with_no_open_obligation_is_superfluous.c";

extern int32 compare(const uint8 left[], const uint8 right[], uint64 bytes) {
    views left[0..bytes];
    views right[0..bytes];
    requires forall (k: uint64) { k < bytes implies defined(left[k]) and defined(right[k]) };
}

int32 compare_self(uint8 bytes[]) {
    views bytes[0..2];
    ensures 1 == 1 by {
        step() by { close(); }
        step() by { close(); }
        close();
    }
}
```

```expect
fail: this step's `by` is superfluous
```
