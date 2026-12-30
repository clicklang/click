# Rewriting a pointer to a local's address decides a null test

A local's address is never null, so `&i != 0` is `true`. Rewriting `q` to `&i`
in `q != 0` leaves that same claim.

```c filename=f.c
int f(void) {
    int i;
    i = 1;
    return i;
}
```

```click
verifying "f.c";

int32 f() {
    ensures result == 1;
} by {
    step();
    step();
    have exists (p: int32*) { p == &i } by {
        witness(&i);
        close();
    }
    let q = obtain(exists (p: int32*) { p == &i });
    have q == &i by { close(); }
    have q != 0 by {
        rewrite(q, &i);
        close();
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
