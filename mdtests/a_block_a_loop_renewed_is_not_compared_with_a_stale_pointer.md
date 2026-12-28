# A block a loop renewed is not compared with a pointer that may be stale

Each pass may replace the block `n` is to, and the loop head forgets which call
returned it.

```c filename=t.c
int *renew(int *n);
void drop(int *n);
int f(int *q, int *n, int k) {
    int i = 0;
    while (i < k) {
        n = renew(n);
        i = i + 1;
    }
    int d = q == n;
    drop(n);
    return d;
}
```

```click
verifying "t.c";

resource cell(h: int32*) {
    field v: int32;
    owns h[0..1];
    owns allocation(h, 4);
}

extern int32* renew(int32* n) {
    consumes c: cell(n);
    produces r: cell(result);
}

extern void drop(int32* n) {
    consumes c: cell(n);
}

int32 f(int32* q, int32* n, int32 k) {
    consumes c: cell(n);
    ensures result == 0 or result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        decreases k - i;
        owns c: cell(n);
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
