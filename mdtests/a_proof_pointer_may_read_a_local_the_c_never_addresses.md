# A read through a pointer a proof binds sees a store to any local

`p` may be `&i`, whose value `i = 2` changes, though the C never takes that
address. The read must not be named as if the store could not reach it.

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
    ensures result == 2;
} by {
    step();
    step();
    step();
    let before = statement(2).entry;
    have forall (p: int32*) { at(before, p[0]) == p[0] } by {
        intro() { close(); }
    }
    instantiate(forall (p: int32*) { at(before, p[0]) == p[0] }, &i);
    step();
    close();
}
```

```expect
fail: could not establish `at(statement(2).entry, p[0]) == p[0]`
```
