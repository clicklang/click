# An unwritten clause at a bounded index is not read

The `requires` only place the clause. Its element still holds no value.

```c filename=t.c
int f(int *p, int j) {
    return p[j + 1];
}
```

```click
verifying "t.c";

int32 f(int32* p, int32 j) {
    requires 0 <= j;
    requires j <= 100;
    owns uninitialized((p + (j + 1))[0..1]);
    ensures 0 == 0;
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: read of uninitialized storage
```
