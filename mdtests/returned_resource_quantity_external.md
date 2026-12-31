# An unproved result does not carry a checked bound

An external declaration has no verified exit that establishes the bound.

```c filename=transfer.c
extern int get(int *p);
int caller(int *p) { return get(p); }
```

```click
verifying "transfer.c";
resource cell(p: int32*) { owns *p; }

extern int32 get(int32* p) {
    produces result of cell(p);
}
int32 caller(int32* p) {
    ensures 0 <= result;
}
```

```expect
fail: declared resource quantity is not known nonnegative
```
