# A fold does not write a byte at a known index

`x` names `p[1]` by an index whose value only a fact gives. Folding and
unfolding `two(p)` writes nothing, so the byte is still unwritten and `join`
cannot return it as initialized.

```c filename=join.c
void join(unsigned char *p, unsigned char *x, int i) { }
```

```click
verifying "join.c";

resource two(q: uint8*) { owns q[0..2]; }

void join(uint8* p, uint8* x, int32 i) {
    requires x == p + i;
    requires i == 1;
    consumes p[0..1];
    consumes uninitialized(x[0..1]);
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
