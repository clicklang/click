# A fold after a loop reads no quotient of an unwritten cell

The loop writes `p[0]` and leaves `p[1]` as the caller lent it, unwritten.

```c filename=q.c
int f(int *p) {
    int i = 0;
    while (i < 3) {
        i = i + 1;
        p[0] = 5;
    }
    return 0;
}
```

```click
verifying "q.c";

abstract resource tok(k: int32);

resource box(p: int32*) {
    owns *p;
    owns p[1..2];
    owns tok(p[1] / 2);
}

int32 f(int32* p) {
    consumes uninitialized(p[0..2]);
    consumes tok(3);
    produces box(p);
} by {
    step();
    step();
    loop {
        decreases 3 - i;
        invariant 0 <= i and i <= 3;
    }
    fold(box(p));
    step_until(function.exit);
}
```

```expect
fail: could not evaluate member 3 of composite `box`
```
