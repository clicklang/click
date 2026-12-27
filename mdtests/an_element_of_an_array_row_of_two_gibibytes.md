# An element of a row of 2 GiB or more has its own address

```c filename=run.c
struct s { signed char a[1][2200000000UL]; };
int f(struct s *n, long i) { return 0; }
```

```click
verifying "run.c";

int32 f(struct s* n, int64 i) {
    requires i == 1;
    ensures &n->a[0][5] == &n->a[0][5];
    ensures address(&n->a[i][0]) == address(&n->a[0][0]) + 2200000000;
}
```

```expect
pass
```
