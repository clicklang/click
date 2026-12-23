# A viewed resource may not separate a pointer from itself

`both` views `cursor(p)` and owns `*q`, so it may conclude `p != q`. A caller
that could fold `cursor(p)` over memory it still owns would pass one pointer for
both and prove anything.

```c filename=main.c
int both(int *p, int *q) { int a = *p; *q = a + 1; return *p; }
int use(int *p) { int r = both(p, p); return r; }
```

```click
resource cursor(p: int32*) { views *p; }
verifying "main.c";
int32 both(int32* p, int32* q) {
    requires *p < 5;
    views cursor(p);
    owns *q;
    ensures p != q;
} by {
    unfold(cursor(p));
    step_until(function.exit);
    close();
}
int32 use(int32* p) {
    requires *p == 0;
    owns *p;
    ensures 0 == 1;
} by {
    fold(cursor(p));
    step_until(function.exit);
    close();
}
```

```expect
fail: `fold(cursor(p))` body views memory no borrow holds
```
