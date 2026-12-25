# A struct array seen as words ends with its block

The array is 24 bytes long, and `p + 100` is 400 bytes in.

```c filename=run.c
struct s { short a; short b; short c; };
struct s gs[4];
int f(int i, int j) {
    int *p = (int *)(void *)(gs + i);
    int *q = p + j;
    return 0;
}
```

```click
verifying "run.c";

int32 f(int32 i, int32 j) {
    requires 0 <= i and i <= 4;
    requires j == 100;
    ensures result == 0;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
