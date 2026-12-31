# A call frees a hidden block beside a view

`c(x)` owns every byte of the block it hides, so the view beside it is of other
bytes. Neither has to be named for the call to end the block.

```c filename=t.c
void end(int *x);
int keep(int *x, int *y) { end(x); return *y; }
```

```click
verifying "t.c";
resource c(x: int32*) { let q: int32* where 0 == 0; owns allocation(q, 4); owns q[0..1]; }
extern void end(int32* x) { consumes c(x); }
int32 keep(int32* x, int32* y) {
    views y[0..1];
    consumes c(x);
    ensures result == old(y[0]);
} by {
    step_until(function.exit);
    close();
}
```

```expect
pass
```
