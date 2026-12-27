# A separation does not outlive a write in an open resource

`with` lists the resource it opened beside its exposed body. The write inside
grows the resource over `d[1]`, so the separation required at entry says
nothing about the resource the scope closes: `put` writes `*slot`.

```c filename=a_separation_does_not_outlive_a_write_in_an_open_resource.c
void put(int *n, int *d) { d[1] = 9; }
void f(int *n, int *d, int *slot) { *n = 2; put(n, d); }
```

```click
verifying "a_separation_does_not_outlive_a_write_in_an_open_resource.c";

resource vec(n: int32*, d: int32*) {
    owns *n;
    owns d[0..*n];
}

void put(int32* n, int32* d) {
    owns vec(n, d);
    requires *n == 2;
    ensures *n == 2;
} by {
    unfold(vec(n, d));
    step();
    fold(vec(n, d));
    step_until(function.exit);
    close();
}

void f(int32* n, int32* d, int32* slot) {
    consumes vec(n, d);
    consumes d[1..2];
    requires *n == 1;
    requires slot == &d[1];
    requires separate(vec(n, d), memory(*slot));
    produces *n;
    produces d[0..2];
    ensures d[1] == old(d[1]);
} by {
    with (vec(n, d)) {
        step();
    }
    have separate(vec(n, d), memory(*slot)) by close();
    step();
    have *slot == old(*slot) by close();
    unfold(vec(n, d));
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `separate(vec(n, d), memory(slot[0..1]))`
```
