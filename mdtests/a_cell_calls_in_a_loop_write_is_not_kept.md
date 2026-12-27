# A cell calls in a loop write is not kept

Each pass makes a block and ends it in a call that may also write `a[0]`.

```c filename=t.c
int *make(void);
void end(int *o, int *p);
int f(int *a) {
    int before = a[0];
    int n = 0;
    while (n < 3) {
        int *m = make();
        end(a, m);
        n = n + 1;
    }
    return a[0] == before;
}
```

```click
verifying "t.c";

resource block(p: int32*) {
    owns p[0..4];
    owns allocation(p, 16);
    fact p != 0;
}

extern int32* make() {
    produces block(result);
}

extern void end(int32* o, int32* p) {
    owns o[0..1];
    consumes block(p);
}

int32 f(int32* a) {
    owns a[0..1];
    ensures result == 1;
} by {
    step();
    step();
    step();
    step();
    loop {
        owns a[0..1];
        invariant 0 <= n and n <= 3;
        decreases 3 - n;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures result == 1` failed
```
