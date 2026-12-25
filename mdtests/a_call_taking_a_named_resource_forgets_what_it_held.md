# A call taking a named resource forgets what it held

The call consumes `box(p)` and returns the same bytes unwritten under its result.

```c filename=t.c
int *w(int *p);
int f(int *p) {
    *p = 1;
    int *q = w(p);
    return *p;
}
```

```click
resource box(q: int32*) {
    owns *q;
}
verifying "t.c";
extern int32* w(int32* p) {
    consumes box(p);
    produces uninitialized(result[0..1]);
    ensures result == p;
}
int32 f(int32* p) {
    consumes *p;
    ensures result == result;
} by {
    step();
    step();
    fold(box(p));
    step_until(function.exit);
    close();
}
```

```expect
fail: read of uninitialized storage
```
