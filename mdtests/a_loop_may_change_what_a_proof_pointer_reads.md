# A loop that changes a local the C never addresses changes a proof's pointer read

`p` may be `&i`, which the loop assigns, though `i` is in no written range.

```c filename=f.c
int f(int n) {
    int i;
    i = 0;
    while (i < 3) {
        i = i + 1;
    }
    return i;
}
```

```click
verifying "f.c";

int32 f(int32 n) {
    ensures result == 3;
} by {
    step();
    step();
    let before = statement(2).entry;
    loop {
        invariant i <= 3;
        invariant i >= 0;
        decreases 3 - i;
    }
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
