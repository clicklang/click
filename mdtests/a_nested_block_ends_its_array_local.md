# A nested block ends its array local

The lifetime of an object declared in a block ends with the block (C11 6.2.4p6). The
array's name decays to a pointer that dangles after the block.

```c filename=block.c
int f(void) {
    int *p;
    { int x[2]; x[0] = 5; x[1] = 6; p = x; }
    return p[0];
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
