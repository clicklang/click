# a step's plain `by` proves the one obligation its fast path leaves open

`compare` requires each compared byte to be defined. The caller's viewed
range implies that, but no fact states the quantified requirement, so the call
step leaves exactly that obligation open. A plain `by` proves it at the step's
pre-state.

```c filename=step_by_proves_its_one_open_obligation.c
int32 compare(const uint8 left[], const uint8 right[], uint64 bytes);
int32 compare_self(uint8 bytes[]) {
    return compare(bytes, bytes, 2);
}
```

```click
verifying "step_by_proves_its_one_open_obligation.c";

extern int32 compare(const uint8 left[], const uint8 right[], uint64 bytes) {
    views left[0..bytes];
    views right[0..bytes];
    requires forall (k: uint64) { k < bytes implies defined(left[k]) and defined(right[k]) };
}

int32 compare_self(uint8 bytes[]) {
    views bytes[0..2];
    ensures 1 == 1 by {
        step() by { close(); }
        step();
        close();
    }
}
```

```expect
pass
```
