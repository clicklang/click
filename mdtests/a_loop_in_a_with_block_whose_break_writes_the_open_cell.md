# A loop in a `with` block whose `break` writes the open cell

The loop ends when `n` is false, with `*p` as it was, or at the `break`, after
a write to `*p`. Both exits own the open cell. Opening `cell(p)` also recorded
a view of it, which the write dropped, and that is no difference between the
exits.

```c filename=exits.c
void direct(int *p, int n) {
    while (n) { *p = 1; break; }
}
```

```click
verifying "exits.c";

resource cell(p: int32*) { owns *p; }

void direct(int32* p, int32 n) {
    owns cell(p);
} by {
    with (cell(p)) { loop { decreases 1; } }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
