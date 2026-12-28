# `close()` supplies no address the proof does not write

Nothing here writes `&i` as a value, so `i` stays apart from every bound
pointer. `bad2` would refute that at `q := &i`, so no search may pick that
argument: the program returns 2.

```c filename=f.c
int f(void) {
    int i;
    i = 1;
    i = 2;
    return i;
}
```

```click
verifying "f.c";

theorem differ(a: int32*, b: int32*) {
    requires separate(memory(a[0..1]), memory(b[0..1]));
    ensures a != b;
}

theorem bad2(q: int32*) {
    requires forall (p: int32*) { separate(memory(p[0..1]), memory(q[0..1])) };
    ensures *q != *q by {
        instantiate(forall (p: int32*) { separate(memory(p[0..1]), memory(q[0..1])) }, q);
        apply(differ(q, q));
        close();
    }
}

int32 f() {
    ensures result == 7;
} by {
    step();
    step();
    step();
    have forall (p: int32*) { separate(memory(p[0..1]), memory((&i)[0..1])) } by {
        intro() { close(); }
    }
    have *(&i) != *(&i) by { close(); }
    have false by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `*&i != *&i`
```
