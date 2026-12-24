# An open population member does not keep a cell a call writes

A member of an `authorized` family is still counted while it is open. It does not
keep the value `set` overwrites, so `r` is 7, not 0.

```c filename=an_open_population_member_does_not_keep_a_cell_a_call_writes.c
void set(int *p) {
    *p = 7;
}

int f(int *pool, int *p) {
    set(p);
    int r = *p;
    *p = 0;
    return r;
}
```

```click
verifying "an_open_population_member_does_not_keep_a_cell_a_call_writes.c";

authorized resource slot(pool: int32*, p: int32*) {
    owns *p;
    fact *p == 0;
}

void set(int32* p) {
    owns *p;
    ensures *p == 7;
}

int32 f(int32* pool, int32* p) {
    owns slot(pool, p);
    ensures result == 0;
} by {
    with(slot(pool, p)) {
        step();
        step();
        step();
        step();
        step();
    }
    close();
}
```

```expect
fail: `p[0]` may have changed since earlier in this function
```
