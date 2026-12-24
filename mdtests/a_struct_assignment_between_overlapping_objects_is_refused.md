# A struct assignment between overlapping objects is refused

`*p` and `*q` share `m[1]`, which C11 6.5.16.1p3 makes undefined. Copying one
field at a time gives 1 in `m[2]`; GCC and Clang give 2.

```c filename=copy.c
struct s { int a; int b; };
int f(void) {
    int m[3];
    m[0] = 1;
    m[1] = 2;
    m[2] = 3;
    struct s *p = (struct s *)(void *)m;
    struct s *q = (struct s *)(void *)(m + 1);
    *q = *p;
    return m[2];
}
```

```click
verifying "copy.c";

int32 f() {
    ensures result == 1;
}
```

```expect
fail: struct assignment between partially overlapping objects
```
