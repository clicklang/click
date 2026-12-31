# A call borrows two equal resources in two clauses

`h(k)` hides its pointer, so the two `f` holds are separate blocks. Each clause
of `two` borrows one of them, and both come back.

```c filename=t.c
void two(int k);
int f(int k) {
    two(k);
    return 0;
}
```

```click
verifying "t.c";

resource h(k: int32) { let r: int32* where 0 == 0; owns r[0..1]; owns allocation(r, 4); }

extern void two(int32 k) { owns h(k); owns h(k); }

int32 f(int32 k) {
    owns h(k);
    owns h(k);
    ensures result == 0;
} by {
    step();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
