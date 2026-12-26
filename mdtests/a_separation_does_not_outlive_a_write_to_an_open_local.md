# A separation does not outlive a write to an open local

The resource owns the local `x` through its address, so assigning `x` in the
scope changes what the resource covers. A local whose address is never taken
cannot be owned that way
(`a_separation_survives_a_scope_that_changes_no_memory.md`).

```c filename=a_separation_does_not_outlive_a_write_to_an_open_local.c
void f(int *d, int *slot) {
    int x;
    int *p;
    x = 1;
    p = &x;
    x = 2;
}
```

```click
verifying "a_separation_does_not_outlive_a_write_to_an_open_local.c";

resource vec(n: int32*, d: int32*) {
    owns *n;
    owns d[0..*n];
}

void f(int32* d, int32* slot) {
    owns d[0..2];
    requires slot == &d[1];
} by {
    step();
    step();
    step();
    step();
    fold(vec(&x, d));
    have separate(vec(&x, d), memory(*slot)) by close();
    with (vec(&x, d)) {
        step();
    }
    have separate(vec(&x, d), memory(*slot)) by close();
    unfold(vec(&x, d));
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `separate(vec(&x, d), memory(slot[0..1]))`
```
