# A fold after a loop does not keep an old quotient

The loop may have changed `p[1]`, and no invariant says otherwise, so the held
`tok` is not the one the body names now.

```c filename=q.c
int f(int *p) {
    int i = 0;
    while (i < 3) {
        i = i + 1;
        p[1] = 5;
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
    owns box(p);
} by {
    step();
    step();
    unfold(box(p));
    loop {
        decreases 3 - i;
        invariant 0 <= i and i <= 3;
    }
    fold(box(p));
    step_until(function.exit);
}
```

```expect
fail: missing resource fact `tok(
```
