# A row of 2 GiB or more is not a negative step

```c filename=run.c
struct s { signed char a[1][2200000000UL]; };
int f(struct s *n) { return 0; }
```

```click
verifying "run.c";

int32 f(struct s* n) {
    ensures &n->a[1][0] < &n->a[0][0];
}
```

```expect
fail: unclosed goal
```
