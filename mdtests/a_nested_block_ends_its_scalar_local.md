# A nested block ends its scalar local

The lifetime of an object declared in a block ends with the block (C11 6.2.4p6), so
`p` dangles after the inner block and reading `*p` is undefined. GCC at `-O2`
returns 0 here, not 5.

```c filename=block.c
int f(void) {
    int *p;
    { int x = 5; p = &x; }
    { int y = 6; int *q = &y; *q = 7; return *p; }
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
