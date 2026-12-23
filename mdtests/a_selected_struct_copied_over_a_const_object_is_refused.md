# A selected struct copied over a const object is refused

Writing to an object defined `const` through a pointer without the qualifier is
undefined (C11 6.7.3p6), as it is for a scalar store. GCC at `-O2` returns 1.

```c filename=copy.c
struct s { int x; };
int f(int c) {
    struct s v;
    struct s w;
    const int k = 1;
    v.x = 2;
    w.x = 2;
    struct s *p = (struct s *)(void *)&k;
    *p = c ? v : w;
    return k;
}
```

```click
verifying "copy.c";

int32 f(int32 c) {
    ensures result == 2;
}
```

```expect
fail: invalid memory access
```
