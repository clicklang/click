# A predicate that reads through a cast pointer ends at a store

`a` is a `void *`, so the fact records its state with `r` alone. The store
writes the block `a` points to and ends the fact.

```c filename=p.c
int l(int *r) {
    int x = 7;
    r[0] = 0;
    int *p = &x;
    p[0] = 1;
    return x;
}
```

```click
verifying "p.c";

predicate P(a: void*, r: int32*) { (a as (int32 *))[0] == 7 and r[0] == r[0] }

int32 l(int32* r) {
    owns r[0..1];
    ensures result == 1;
} by {
    step();
    step();
    step();
    step();
    step();
    have P(&x, r) by {
        reveal(P(&x, r));
        close();
    }
    step();
    have P(&x, r) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail:could not establish `P(&x, r)`
```
