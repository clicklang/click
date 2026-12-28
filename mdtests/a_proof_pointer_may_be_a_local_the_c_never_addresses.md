# A pointer a proof binds may be a local the C never addresses

The C never writes `&i`, so no pointer it computes is `&i`. A proof can write
it: the `forall` would give `&i != &i` and prove any result.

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

int32 f() {
    ensures result == 7;
} by {
    step();
    step();
    have forall (p: int32*) { p != &i } by {
        intro() { close(); }
    }
    instantiate(forall (p: int32*) { p != &i }, &i);
    step();
    step();
    close();
}
```

```expect
fail: could not establish `p != &i`
```
