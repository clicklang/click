# A statement expression ends its local

The lifetime of an object declared in a block ends with the block (C11 6.2.4p6), and a
GNU statement expression's body is a block.

```c filename=block.c
int f(void) {
    int *p;
    int r = ({ int x = 5; p = &x; x; });
    return r + *p;
}
```

```click
verifying "block.c";

int32 f() {
    ensures result == 10;
}
```

```expect
fail: invalid memory access
```
