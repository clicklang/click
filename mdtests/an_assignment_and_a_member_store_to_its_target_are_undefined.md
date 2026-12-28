# An assignment and a member store to its own target are unsequenced

C11 6.5p2: `p->a` is `x` itself.

```c filename=order.c
struct s { int a; };
int f(void) {
    int x = 0;
    struct s *p = (struct s *)(void *)&x;
    x = (p->a = 3) + 1;
    return x;
}
```

```click
verifying "order.c";
int32 f() { ensures result == 4; }
```

```expect
fail: must be separate from `x`, updated without a sequence point between them
```
