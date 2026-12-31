# A call borrows a hidden block beside a view

The call may give `c(x)` back around another block, but owns every byte of the
one it was lent. The view beside it stays readable.

```c filename=t.c
void end(int *x);
int keep(int *x, int *y) { end(x); return *y; }
```

```click
verifying "t.c";
resource c(x: int32*) { let q: int32* where 0 == 0; owns allocation(q, 4); owns q[0..1]; }
extern void end(int32* x) { owns c(x); }
int32 keep(int32* x, int32* y) {
    views y[0..1];
    owns c(x);
    ensures result == old(y[0]);
} by {
    step_until(function.exit);
    close();
}
```

```expect
pass
```
