# The range of an index into a nested member past 2 GiB

A member more than 2 GiB into an enclosing member states the same range as one
near its start.

```c filename=run.c
struct in { int a; int u[3]; };
struct mid { signed char pad[2200000000UL]; struct in s; struct in q[2]; };
struct b { int x; struct mid m; int w; };
struct b go;
int member(struct b *n, int i) { return 0; }
int element(struct b *n, int i) { return 0; }
int global(int i) { return 0; }
```

```click
verifying "run.c";

int32 member(struct b* n, int32 i) {
    requires defined(n->m.s.u + i);
    ensures 0 <= i and i <= 3;
}
int32 element(struct b* n, int32 i) {
    requires defined(&n->m.q[i].a);
    ensures 0 <= i and i <= 1;
}
int32 global(int32 i) {
    requires i == 3;
    ensures defined(go.m.s.u + i);
    ensures defined(&go.m.s.a);
}
```

```expect
pass
```
