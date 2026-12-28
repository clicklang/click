# A separation does not hold in an open resource a loop writes

The first write in the scope puts `d[1]` in what the resource covers, so it is
not separate from `*slot` there, although the second takes it out again.

```c filename=a_separation_does_not_hold_in_an_open_resource_a_loop_writes.c
void f(int *n, int *d, int *slot) {
    int i;
    i = 0;
    while (i < 1) {
        *n = 2;
        *n = 1;
        i = i + 1;
    }
}
```

```click
verifying "a_separation_does_not_hold_in_an_open_resource_a_loop_writes.c";

resource vec(n: int32*, d: int32*) {
    owns *n;
    owns d[0..*n];
}

void f(int32* n, int32* d, int32* slot) {
    owns vec(n, d);
    owns d[1..2];
    requires *n == 1;
    requires slot == &d[1];
    requires separate(vec(n, d), memory(*slot));
} by {
    step();
    step();
    loop {
        decreases 1 - i;
        invariant 0 <= i;
        invariant i <= 1;
        invariant *n == 1;
        owns vec(n, d);
        owns d[1..2];
        maintain by {
            with (vec(n, d)) {
                step();
                have separate(vec(n, d), memory(*slot)) by close();
                step();
            }
            step();
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `separate(vec(n, d), memory(slot[0..1]))`
```
