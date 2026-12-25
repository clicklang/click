# A struct copy through an `int` pointer names the struct view

Both structs are views of one `int` array and share `m[1]` and `m[2]`, so the
copy is undefined. The unproved obligation has to be stated in terms of `p` and
`q`: `m` counts `int` elements and cannot name a range of structs.

```c filename=views.c
struct s { int a; int b; int c; };
int f(int *m) {
    struct s *p = (struct s *)(void *)m;
    struct s *q = (struct s *)(void *)(m + 1);
    *p = *q;
    return 0;
}
```

```click
verifying "views.c";

int32 f(int32* m) {
    owns m[0..4];
    ensures result == 0;
}
```

```expect
fail: separate(memory(p[0..1]), memory(q[0..1]))
```
