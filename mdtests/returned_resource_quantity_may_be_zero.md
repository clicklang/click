# A returned count may be zero

The caller knows the returned count is nonnegative. A read would require
at least one unit.

```c filename=transfer.c
int ident(int *p, int n) { return n; }
int read_after(int *p, int n) { ident(p, n); return *p; }
```

```click
verifying "transfer.c";
resource cell(p: int32*) { owns *p; }

int32 ident(int32* p, int32 n) {
    consumes n of cell(p);
    produces result of cell(p);
}
int32 read_after(int32* p, int32 n) {
    consumes n of cell(p);
    ensures 0 == 0;
} by {
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: missing resource fact `views p[0]`
```
