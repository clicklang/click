# A cursor is compared with an end stepped from the same pointer

`p` and `end` are both steps from `b`, so the comparison owes no more than the invariant
that says so. This also holds when `b` is null and `n` is 0.

```c filename=t.c
int count(int *b, int n) {
    int *end = b + n;
    int *p = b;
    int c = 0;
    while (p != end) {
        p = p + 1;
        c = c + 1;
    }
    return c;
}
```

```click
verifying "t.c";

int32 count(int32* b, int32 n) {
    requires 0 <= n;
    views b[0..n];
    ensures 0 <= result and result <= n;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= c and c <= n;
        invariant p == b + c;
        decreases n - c;
        maintain by {
            have c != n by {
                if c == n {
                    have p == end by {
                        rewrite(p, b + c);
                        rewrite(end, b + n);
                        rewrite(c, n);
                        close();
                    }
                    close();
                } else {
                    close();
                }
            }
            step();
            have p == b + (c + 1) by {
                rewrite(at(loop(0).head, p), b + c);
                close();
            }
            step();
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
