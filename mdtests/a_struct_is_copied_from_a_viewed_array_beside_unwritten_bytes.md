# A struct is copied out of a viewed array beside unwritten bytes

```c filename=t.c
struct s { int a; int b; };
int f(int *p, struct s *q, int i, int n) {
    struct s v;
    v = *(q + i);
    return v.b;
}
```

```click
verifying "t.c";

int32 f(int32* p, struct s* q, int32 i, int32 n) {
    owns uninitialized(p[0..4]);
    views q[0..n];
    requires 0 <= i and i < n;
    ensures result == result;
}
```

```expect
pass
```
