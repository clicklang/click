# `defined(n->t + i)` splits into the member and the range

Each part of the claim can be written: `defined(n->t)` says `n` may be used to
reach the array member, and the rest is the range of `i`. The member can hold
numbers, pointers or structs.

```c filename=run.c
struct in { int a; int b; };
struct outer { int x; int t[3]; int *p[2]; struct in s[2]; int y; };
int numbers(struct outer *n, int i) { return 0; }
int pointers(struct outer *n, int i) { return 0; }
int structs(struct outer *n, int i) { return 0; }
```

```click
verifying "run.c";

int32 numbers(struct outer* n, int32 i) {
    requires defined(n->t + i) and i == 1;
    ensures defined(n->t + 1);
} by {
    have defined(n->t);
    have defined(n->t + i) and i == 1;
}
int32 pointers(struct outer* n, int32 i) {
    requires defined(n->p + i) and i == 1;
    ensures defined(n->p + 1);
} by {
    have defined(n->p);
    have defined(n->p + i) and i == 1;
}
int32 structs(struct outer* n, int32 i) {
    requires defined(n->s + i) and i == 1;
    ensures defined(n->s + 1);
} by {
    have defined(n->s);
    have defined(n->s + i) and i == 1;
}
```

```expect
pass
```
