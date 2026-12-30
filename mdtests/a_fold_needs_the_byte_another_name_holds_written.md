# A fold needs the byte another name holds written

`x` is `p + 1` by an index the facts give, and nobody writes the byte there.

```c filename=named.c
void f(unsigned char *p, unsigned char *x, int i) { *p = 3; }
```

```click
verifying "named.c";

resource two(q: uint8*) { owns q[0..2]; }

void f(uint8* p, uint8* x, int32 i) {
    requires x == p + i;
    requires i == 1;
    consumes p[0..1];
    consumes uninitialized(x[0..1]);
    produces two(p);
} by {
    step();
    fold(two(p));
    step_until(function.exit);
    close();
}
```

```expect
fail: holds `p[0..2]` as initialized memory, but this function has not initialized every byte of it
```
