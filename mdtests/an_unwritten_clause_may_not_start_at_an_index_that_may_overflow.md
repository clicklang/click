# An unwritten clause may not start at an index that may overflow

Nothing bounds `j`, so `j + 1` may have no value.

```c filename=t.c
int f(int *p, int j) {
    return 0;
}
```

```click
verifying "t.c";

int32 f(int32* p, int32 j) {
    owns uninitialized((p + (j + 1))[0..1]);
    ensures result == 0;
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: segment base may have undefined behavior the facts do not rule out
```
