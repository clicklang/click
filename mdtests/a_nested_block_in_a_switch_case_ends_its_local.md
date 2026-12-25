# A nested block in a switch case ends its local

The lifetime of an object declared in a block ends with the block (C11 6.2.4p6). The
block ends before the rest of its case runs.

```c filename=block.c
int f(void) {
    int *p;
    int r = 0;
    switch (1) {
    case 1: {
        int x = 5;
        p = &x;
    }
        r = *p;
        break;
    default:
        break;
    }
    return r;
}
```

```click
verifying "block.c";

int32 f() {
    ensures result == 5;
}
```

```expect
fail: invalid memory access
```
