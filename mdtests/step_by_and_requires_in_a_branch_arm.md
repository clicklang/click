# `step(...) by` and `requires` entries in a `branch` arm

A step written with the proof of its open obligation is checked inside a
`branch` arm as at the top of a claim: `compare` and `memcmp` owe the
definedness of the bytes they read, which the `by` body or the `requires`
entry proves. `memcmp` also owes non-null pointers for a zero count, which the
entry leaves to the implicit closer.

```c filename=step_by_in_a_branch_arm.c
int32 compare(const uint8 left[], const uint8 right[], uint64 bytes);
int32 compare_by(uint8 bytes[], int32 c) {
    if (c > 0) {
        return compare(bytes, bytes, 2);
    }
    return 0;
}
int32 compare_requires(uint8 bytes[], int32 c) {
    if (c > 0) {
        return memcmp(bytes, bytes, 2);
    }
    return 0;
}
```

```click
verifying "step_by_in_a_branch_arm.c";

extern int32 compare(const uint8 left[], const uint8 right[], uint64 bytes) {
    views left[0..bytes];
    views right[0..bytes];
    requires forall (k: uint64) { k < bytes implies defined(left[k]) and defined(right[k]) };
}

int32 compare_by(uint8 bytes[], int32 c) {
    views bytes[0..2];
    ensures 1 == 1 by {
        branch {
            true => {
                step() by { close(); }
                step();
                close();
            }
            false => {}
        }
        step();
        close();
    }
}

int32 compare_requires(uint8 bytes[], int32 c) {
    views bytes[0..2];
    ensures 1 == 1 by {
        branch {
            true => {
                step() {
                    requires forall (k: uint64) { k < 2 implies defined(bytes[k]) and defined(bytes[k]) } by close();
                }
                step();
                close();
            }
            false => {}
        }
        step();
        close();
    }
}
```

```expect
pass
```
