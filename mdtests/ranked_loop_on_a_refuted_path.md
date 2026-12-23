# A ranked loop on a refuted path verifies

In the arm for `n > 0` the loop always leaves through `return 1`, so the path
after the loop is refuted. The loop has a measure, so `down` still returns.

```c filename=down.c
int down(int n) {
    if (n > 0) {
        while (n > 0) {
            if (n == 1) {
                return 1;
            }
            n = n - 1;
        }
    }
    return 0;
}

int top(void) {
    return down(3);
}
```

```click
verifying "down.c";

int32 down(int32 n) {
    ensures n > 0 implies result == 1;
} by {
    branch {
        true => {
            loop {
                decreases n;
                invariant n > 0;
            }
        }
        false => { }
    }
}

int32 top() {
    ensures result == 1;
}
```

```expect
pass
```
