# Two `break`s, one of which writes, owe the invariant

The guard is never false, so the loop leaves only by its `break`s, and the first
one writes `*p`.

```c filename=two_breaks_one_of_which_writes_owe_the_invariant.c
void f(int *p, int n) {
    while (1) {
        if (n) {
            *p = -1;
            break;
        }
        break;
    }
}
```

```click
verifying "two_breaks_one_of_which_writes_owe_the_invariant.c";

void f(int32* p, int32 n) {
    owns *p;
    ensures *p == old(*p);
} by {
    loop {
        decreases 1;
        invariant *p == old(*p);
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: unclosed goal
```
