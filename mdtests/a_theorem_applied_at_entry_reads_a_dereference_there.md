# A theorem applied at an earlier state reads every form there

The theorem is proved for one memory. Applied at `old(p)`, its clauses are
read at entry whole: `*q`, an alias of `q`, and a pointer unpacked from a value
all mean the entry array, as `q[0]` does.

```c filename=a_theorem_applied_at_entry_reads_a_dereference_there.c
void w(int *p) { p[0] = 1; }
```

```click
verifying "a_theorem_applied_at_entry_reads_a_dereference_there.c";

spec enum Slot { Empty, Full(int32*) }

theorem by_dereference(q: int32*, x: int32) {
    requires q[0] == x;
    ensures *q == x by { close(); }
}

theorem by_alias(q: int32*, x: int32) {
    requires q[0] == x;
    ensures (let r = q; r[0]) == x by { close(); }
}

theorem by_unpacking(q: int32*, x: int32) {
    requires q[0] == x;
    ensures (match Slot::Full(q) { Slot::Empty => 0, Slot::Full(r) => r[0] }) == x by { close(); }
}

void w(int32* p) {
    owns p[0..1];
    requires p[0] == 7;
    ensures p[0] == 1;
} by {
    step_until(function.exit);
    apply(by_dereference(old(p), 7));
    have old(*p) == 7 by { close(); }
    apply(by_alias(old(p), 7));
    apply(by_unpacking(old(p), 7));
    apply(by_dereference(p, 1));
    have *p == 1 by { close(); }
    close();
}
```

```expect
pass
```
