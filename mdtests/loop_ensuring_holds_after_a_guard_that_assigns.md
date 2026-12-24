# `loop ensuring` can state a fact true after a guard that assigns

The invariant bounds `i`, and the guard never changes it.

```c filename=loop.c
int32 f(int32 n) {
    int32 i;
    int32 r;
    i = 0;
    r = 0;
    while (i < 3 && (r = i) < 2) {
        i = i + 1;
    }
    return i;
}
```

```click
verifying "loop.c";

int32 f(int32 n) {
    ensures 0 <= result and result <= 3;
} by {
    step_until(loop(0).entry);
    loop ensuring { fact 0 <= i and i <= 3; } {
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
    }
    have i <= 3 by close();
}
```

```expect
pass
```
