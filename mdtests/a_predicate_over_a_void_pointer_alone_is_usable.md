# A predicate over a `void *` alone can be proved and used

`P(r)` reads `r[0]` where it is written: at entry here.

```c filename=p.c
int l(int *r) {
    r[0] = 1;
    return r[0];
}
```

```click
verifying "p.c";

predicate P(a: void*) { (a as (int32*))[0] == 7 }

int32 l(int32* r) {
    owns r[0..1];
    requires r[0] == 7;
    ensures result == 1;
} by {
    have P(r) by {
        reveal(P(r));
        close();
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
