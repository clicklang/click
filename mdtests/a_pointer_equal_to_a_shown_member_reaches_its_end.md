# A pointer equal to a member the state knows reaches its end

The evidence may be a claim about the member, a claim about the pointer, memory
held, or a global whose size the declaration gives.

```c filename=run.c
struct b { int x; int z[6]; int w; };
struct o { int t; struct b in; };
struct b G;
struct o H;

int claimed(struct b *n, int *q) {
    int *y = q + 6;
    return 0;
}

int positioned(struct b *n, int *q) {
    int *y = q + 6;
    return 0;
}

int held(struct b *n, int *q) {
    int *y = q + 6;
    return 0;
}

int *member(struct b *n) {
    return n->z;
}

int global(void) {
    int *q = member(&G);
    int *y = q + 6;
    return 0;
}

int nested(void) {
    int *q = member(&H.in);
    int *y = q + 6;
    return 0;
}
```

```click
verifying "run.c";

int32 claimed(struct b* n, int32* q) {
    requires q == n->z;
    requires defined(n->z);
    ensures result == 0;
}

int32 positioned(struct b* n, int32* q) {
    requires q == n->z;
    requires defined(q + 6);
    ensures result == 0;
}

int32 held(struct b* n, int32* q) {
    requires q == n->z;
    views n->z;
    ensures result == 0;
}

int32* member(struct b* n) {
    requires defined(n->z);
    ensures result == n->z;
}

int32 global() { ensures result == 0; }

int32 nested() { ensures result == 0; }
```

```expect
pass
```
