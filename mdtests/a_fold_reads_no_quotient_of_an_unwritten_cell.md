# A fold reads no quotient of an unwritten cell

Only a held body's cells count as written. A fold has to show it, which
it is asked before the quotient is read.

```c filename=q.c
int f(int *p) { return 0; }
```

```click
verifying "q.c";

abstract resource tok(k: int32);

resource half(p: int32*) {
    owns *p;
    owns tok(*p / 2);
}

int32 f(int32* p) {
    consumes uninitialized(p[0..1]);
    consumes tok(3);
    produces half(p);
} by {
    step_until(function.exit);
    fold(half(p));
}
```

```expect
fail: holds `p[0]` as initialized memory, but this function has not initialized every byte of it
```
