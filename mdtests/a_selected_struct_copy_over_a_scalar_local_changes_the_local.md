# A selected struct copy over a scalar local changes the local

`p` holds the address of `x`, and C11 6.5p7 lets an aggregate containing an
`int` access it. A read of the name `x` after the copy is the copied value.

```c filename=copy.c
struct s { int a; };
int f(int c) {
    int x = 1;
    struct s v; struct s w;
    v.a = 5; w.a = 6;
    void *q = &x;
    struct s *p = q;
    *p = c ? v : w;
    return x;
}
```

```click
verifying "copy.c";

int32 f(int32 c) {
    requires c != 0;
    ensures result == 5;
}
```

```expect
pass
```
