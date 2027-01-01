# A pointer read before a loop stays usable after a call that keeps its block

`renew` says that `b[0]` is unchanged, so it kept the block.

```c filename=t.c
void renew(int **b);
int f(int **b, int *w, int n) {
    int *x = b[0];
    int i = 0;
    while (i < n) {
        w[0] = 1;
        i = i + 1;
    }
    renew(b);
    return x == w;
}
```

```click
verifying "t.c";

resource boxed(b: int32**) {
    owns b[0..1];
    owns b[0][0..1];
    owns allocation(b[0], 4);
}

extern void renew(int32** b) { owns boxed(b); ensures b[0] == old(b[0]); }

int32 f(int32** b, int32* w, int32 n) {
    owns boxed(b);
    owns w[0..1];
    requires 0 <= n;
    ensures 0 == 0;
} by {
    unfold(boxed(b));
    step();
    step();
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        invariant b[0] == x;
    }
    fold(boxed(b));
    step();
    unfold(boxed(b));
    have b[0] == x by { close(); }
    have viewable(x[0..1]) by { close(); }
    step_until(function.exit);
    fold(boxed(b));
    close();
}
```

```expect
pass
```
