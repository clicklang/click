# An active output still needs separation from the entry owners

The return value activates a new output. Its address has no established
relationship to the jointly borrowed cells. Report the actual boundary.

```c filename=missing_output.c
int unchanged(int *x, int *y, int *z) { return 0; }
```

```click
verifying "missing_output.c";
int32 unchanged(int32* x, int32* y, int32* z) {
    owns *x;
    owns *y;
    if result == 0 { produces *z; }
} by {
    step();
    close();
    close();
    close();
}
```

```expect
fail: separate(memory(z[0]), (memory(x[0]) * memory(y[0])))
```
