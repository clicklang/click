# A viewed resource may not alias the memory its caller still owns

`use` owns `*p` and passes it to `both` twice: once inside `cursor(p)`, which
`both` only views, and once as the cell `both` writes. `both` would prove 0 and
return 1, so `use` may not fold the cursor.

```c filename=main.c
int both(int *p, int *q) { int a = *p; *q = a + 1; return *p; }
int use(int *p) { int r = both(p, p); return r; }
```

```click
resource cursor(p: int32*) { views *p; }
verifying "main.c";
int32 both(int32* p, int32* q) {
    requires *p == 0;
    views cursor(p);
    owns *q;
    ensures result == 0;
} by {
    unfold(cursor(p));
    step_until(function.exit);
    close();
}
int32 use(int32* p) {
    requires *p == 0;
    owns *p;
    ensures result == 0;
} by {
    fold(cursor(p));
    step_until(function.exit);
    close();
}
```

```expect
fail: `fold(cursor(p))` body views memory no borrow holds
```
