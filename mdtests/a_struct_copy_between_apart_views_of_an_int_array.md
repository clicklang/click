# A struct copy between separate views of an `int` array

The two views share no element.

```c filename=views.c
struct s { int a; int b; int c; };
int f(int *m) {
    struct s *p = (struct s *)(void *)m;
    struct s *q = (struct s *)(void *)(m + 3);
    *p = *q;
    return m[1];
}
```

```click
verifying "views.c";

int32 f(int32* m) {
    owns m[0..6];
    ensures result == old(m[4]);
}
```

```expect
pass
```
