# A separation survives a scope that changes no memory

Opening a resource and closing it around a read leaves it covering what it did.
The other resources held beside an open one keep what was known of them across
a write in the scope, and are separate from its body.

```c filename=a_separation_survives_a_scope_that_changes_no_memory.c
void f(int *n, int *d, int *m, int *e, int *slot) {
    int x;
    x = *n;
    *n = x + 1;
}
```

```click
verifying "a_separation_survives_a_scope_that_changes_no_memory.c";

resource vec(n: int32*, d: int32*) {
    owns *n;
    owns d[0..*n];
}

void f(int32* n, int32* d, int32* m, int32* e, int32* slot) {
    consumes vec(n, d);
    owns vec(m, e);
    produces *n;
    produces d[0..1];
    requires *n == 1;
    requires separate(vec(n, d), memory(*slot));
    requires separate(vec(m, e), memory(*slot));
    ensures separate(vec(m, e), memory(*slot));
} by {
    step();
    with (vec(n, d)) {
        step();
    }
    have separate(vec(n, d), memory(*slot)) by close();
    unfold(vec(n, d));
    with (vec(m, e)) {
        have separate(memory(*n), memory(*m)) by close();
        have separate(vec(m, e), memory(*slot)) by close();
    }
    step();
    have separate(vec(m, e), memory(*slot)) by close();
    step();
    close();
}
```

```expect
pass
```
