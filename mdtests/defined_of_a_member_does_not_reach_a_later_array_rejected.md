# `defined(&n->x)` says nothing of the array after it

The small twin of `defined_of_a_member_does_not_reach_one_of_two_gibibytes_rejected.md`.

```c filename=run.c
struct b { int x; int z[6]; int w; };
int f(struct b *n) { return 0; }
```

```click
verifying "run.c";

int32 f(struct b* n) {
    requires defined(&n->x);
    ensures defined(n->z + 1);
}
```

```expect
fail: ensures defined((n->z + 1))
```
