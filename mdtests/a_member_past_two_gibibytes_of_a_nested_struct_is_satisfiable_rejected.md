# A nested member more than 2 GiB into its struct has a positive offset

`s` is 2200000000 bytes into `mid`, which no signed 32-bit integer holds. Read
as negative, the offset put `n->m.s` before `n->m`, and claiming it defined was
a contradiction.

```c filename=run.c
struct in { int a; int u[3]; };
struct mid { signed char pad[2200000000UL]; struct in s; struct in q[2]; };
struct b { int x; struct mid m; int w; };
int f(struct b *n, int i) { return 0; }
```

```click
verifying "run.c";

int32 f(struct b* n, int32 i) {
    requires defined(n->m.s.u + i);
    requires i == 0;
    ensures 0 == 1;
}
```

```expect
fail: ensures 0 == 1
```
