# A fold does not write bytes from an unknown index on

The facts leave open where in `p[0..2]` the unwritten bytes start. Folding and
unfolding `two(p)` writes none of them, so `join` cannot return the range as
initialized.

```c filename=join.c
void join(unsigned char *p, int i) { }
```

```click
verifying "join.c";

resource two(q: uint8*) { owns q[0..2]; }

void join(uint8* p, int32 i) {
    requires 0 <= i and i <= 1;
    consumes p[0..i];
    consumes uninitialized(p[i..2]);
    produces p[0..2];
} by {
    fold(two(p));
    unfold(two(p));
    step_until(function.exit);
    close();
}
```

```expect
fail: has not initialized every byte of it
```
