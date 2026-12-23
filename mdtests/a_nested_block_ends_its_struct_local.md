# A nested block ends its struct local

The lifetime of an object declared in a block ends with the block (C11 6.2.4p6). A
struct's name converts to its address without a written `&` on a scalar, and
its storage ends with the block too.

```c filename=block.c
struct s { int x; };
int f(void) {
    struct s *p;
    { struct s v; v.x = 5; p = &v; }
    return p->x;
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
