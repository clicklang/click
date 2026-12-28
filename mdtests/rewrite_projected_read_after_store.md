# A projected difference cannot cross a write to its cell

The call can change the cell from 1 to 2. The entry equality names the
old read, so it cannot justify replacing the new offset with zero.

```c filename=change.c
void update(unsigned long *i) { *i = 2; }
void attempt(unsigned long *i) { update(i); }
```

```click
verifying "change.c";
void update(uint64* i) {
    owns i[0];
}
void attempt(uint64* i) {
    owns i[0];
    requires (i[0] - 1u64) == 0u64;
    ensures i + (i[0] - 1u64) == i by {
        step();
        step();
        rewrite((old(i[0]) - 1u64), 0u64);
        close();
    }
}
```

```expect
fail: `rewrite` equality does not occur in the current goal
```
