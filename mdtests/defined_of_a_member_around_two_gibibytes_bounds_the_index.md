# The range of an index into a member around 2 GiB

The greatest member size a signed 32-bit integer holds, the next one, and a
larger one state the same kind of range.

```c filename=run.c
struct below { int x; int z[536870911]; int w; };
struct at { int x; int z[536870912]; int w; };
struct above { int x; int z[600000000]; int w; };
int below(struct below *n, int i) { return 0; }
int at(struct at *n, int i) { return 0; }
int above(struct above *n, int i) { return 0; }
int two(struct above *n, int i, int j) { return 0; }
int shown(struct above *n, int i) { return 0; }
```

```click
verifying "run.c";

int32 below(struct below* n, int32 i) {
    requires defined(n->z + i);
    ensures 0 <= i and i <= 536870911;
}
int32 at(struct at* n, int32 i) {
    requires defined(n->z + i);
    ensures 0 <= i and i <= 536870912;
}
int32 above(struct above* n, int32 i) {
    requires defined(n->z + i);
    ensures 0 <= i and i <= 600000000;
}
int32 two(struct above* n, int32 i, int32 j) {
    requires defined(n->z + i) and i == 1 and j == 2;
    ensures defined((n->z + i) + j);
}
int32 shown(struct above* n, int32 i) {
    requires defined(n->z + 0) and 0 <= i and i <= 600000000;
    ensures defined(n->z + i);
}
```

```expect
pass
```
