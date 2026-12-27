# A loop that frees nothing may read a local through its address

Each pass reads `l` through `pp` and then sets it. No object ends in the loop,
so no pass leaves `l` freed.

```c filename=t.c
int f(void) {
    int *l = 0;
    int **pp = &l;
    int u = 0;
    int i = 0;
    while (i < 2) {
        u = *pp == 0;
        l = 0;
        i = i + 1;
    }
    return u;
}
```

```click
verifying "t.c";

int32 f() {
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
}
```

```expect
pass
```
