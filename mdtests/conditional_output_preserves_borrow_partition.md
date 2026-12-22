# An inactive output preserves the entry ownership partition

The caller lent three distinct cells. The inactive output contributes no
cell, so the proof can return the three without restating separation.

```c filename=unchanged.c
int unchanged(int *x, int *y, int *w, int *z) { return 0; }
```

```click
verifying "unchanged.c";
int32 unchanged(int32* x, int32* y, int32* w, int32* z) {
    owns *x;
    owns *y;
    owns *w;
    if result != 0 { produces *z; }
} by {
    step();
    close();
    close();
    close();
    close();
}
```

```expect
pass
```
