# An unwritten byte named from one pointer is written from another

`y` names the unwritten byte, and the program writes it as `x[1]`.

```c filename=t.c
int f(short *p, unsigned char *x, unsigned char *y) { x[1] = 5; return p[0]; }
```

```click
resource box(q: int16*) { owns q[0..1]; }
verifying "t.c";
int32 f(int16* p, uint8* x, uint8* y) {
    consumes uninitialized(y[0..1]);
    consumes x[0..1];
    requires y == (p as (uint8 *)) + 1;
    requires x == (p as (uint8 *));
    ensures result == result;
} by {
    step();
    fold(box(p));
    unfold(box(p));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
