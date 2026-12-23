# A struct assignment leaves its padding unspecified

The copy may carry `e`'s padding byte across or leave `d`'s in place
(C11 6.2.6.1p6). GCC and Clang give 1 here, not the 0 `d` held before.

```c filename=copy.c
struct s { char a; int b; };
int f(void) {
    struct s d;
    struct s e;
    unsigned char *p = (unsigned char *)(void *)&d;
    unsigned char *q = (unsigned char *)(void *)&e;
    p[1] = 0;
    q[1] = 1;
    e.a = 1;
    e.b = 2;
    d = e;
    return p[1];
}
```

```click
verifying "copy.c";

int32 f() {
    ensures result == 0;
}
```

```expect
fail: read of uninitialized storage
```
