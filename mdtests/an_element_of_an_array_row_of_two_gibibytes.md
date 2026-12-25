# An element of a row of 2 GiB or more is read at its own address

```c filename=run.c
struct s { signed char a[1][2200000000UL]; };
int f(struct s *n) { return n->a[0][5]; }
int g(struct s *n) { return 0; }
```

```click
verifying "run.c";

int32 f(struct s* n) {
    views (&n->a[0][5])[0..1];
    ensures result == n->a[0][5];
}
int32 g(struct s* n) {
    ensures &n->a[0][5] == &n->a[0][5];
}
```

```expect
pass
```
