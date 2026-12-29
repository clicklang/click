# A loop may lend a hidden block beside memory it wrote

`c(x)` says that the block it hides is the one at `x`, before the call and
after it, so the call returns the block it was lent. `*h` stays initialized.

```c filename=t.c
void refresh(int *x);

int f(int *x, int n, int *h) {
    *h = 1;
    while (n > 0) {
        refresh(x);
        n = n - 1;
    }
    return *h;
}
```

```click
verifying "t.c";

resource c(x: int32*) {
    let q: int32* where 0 == 0;
    owns allocation(q, 8);
    owns q[0..2];
    fact q == x;
}

extern void refresh(int32* x) {
    owns c(x);
}

int32 f(int32* x, int32 n, int32* h) {
    owns h[0..1];
    owns c(x);
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n;
        owns c(x);
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
