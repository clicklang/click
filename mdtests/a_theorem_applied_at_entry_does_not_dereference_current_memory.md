# A theorem applied at an earlier state does not dereference current memory

If `q[0]` meant the entry value and `*q` the current one, `same(old(p))` would
say `7 == 1`.

```c filename=a_theorem_applied_at_entry_does_not_dereference_current_memory.c
void w(int *p) { p[0] = 1; }
```

```click
verifying "a_theorem_applied_at_entry_does_not_dereference_current_memory.c";

theorem same(q: int32*) { ensures q[0] == *q by { close(); } }

void w(int32* p) {
    owns p[0..1];
    requires p[0] == 7;
    ensures 0 == 1;
} by {
    step_until(function.exit);
    apply(same(old(p)));
    close();
}
```

```expect
fail: `ensures 0 == 1` failed
```
