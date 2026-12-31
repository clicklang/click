# A loop that lends only memory leaves a hidden pointer alone

The loop declares `*out`, so its body never holds `B(b)`. The block that `B(b)`
hides, and the value in it, are the same after the loop.

```c filename=t.c
struct buf { int *d; int n; };
int f(struct buf *b, int *out, int n) {
    int v = b->d[0];
    while (n > 0) {
        *out = n;
        n = n - 1;
    }
    return v == b->d[0];
}
```

```click
verifying "t.c";

resource B(b: struct buf*) {
    owns *b;
    let q: int32* where b->d == q;
    owns q[0..1];
}

int32 f(struct buf* b, int32* out, int32 n) {
    requires aligned(b, 8);
    requires n >= 0;
    owns B(b);
    owns *out;
    ensures result == 1;
} by {
    unfold(B(b));
    step();
    step();
    fold(B(b));
    loop { owns *out; decreases n; }
    unfold(B(b));
    step();
    fold(B(b));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
