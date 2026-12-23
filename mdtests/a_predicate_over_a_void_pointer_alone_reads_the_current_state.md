# A predicate over a `void *` alone reads the state it is written in

The precondition gives `P(r)` at entry. The store makes it false at exit.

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
    ensures P(r);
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
fail:`ensures P(r)` failed
```
