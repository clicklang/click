# A local three nested loops set may end each pass

Nothing is freed. The outermost loop sets `z` last, so its value at the start of a pass is marked, and the
inner loops may end a pass with the value they started with.

```c filename=t.c
int f(void) {
    int s = 0;
    int *w = &s;
    int *z = 0;
    int **h = &z;
    int n = 0;
    int i = 0;
    int j = 0;
    while (n < 2) {
        i = 0;
        while (i < 2) {
            j = 0;
            while (j < 2) {
                *h = w;
                j = j + 1;
            }
            i = i + 1;
        }
        z = 0;
        n = n + 1;
    }
    return 0;
}
```

```click
verifying "t.c";


int32 f() {
    ensures true;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= n and n <= 2;
        decreases 2 - n;
        maintain by {
            step_until(loop(1).entry);
            loop {
                invariant 0 <= i and i <= 2;
                decreases 2 - i;
                maintain by {
                    step_until(loop(2).entry);
                    loop {
                        invariant 0 <= j and j <= 2;
                        decreases 2 - j;
                    }
                }
            }
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
