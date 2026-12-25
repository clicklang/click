# A store keeps a viewed field beside its siblings

`a[1]` is owned and `b->p` is borrowed, so the store cannot change `b->p`, even
with another field of `b` held at the same base.

```c filename=t.c
struct box { int *p; int v; };
int f(struct box *b, int **a, int *r) {
    int *x = b->p;
    a[1] = r;
    return b->p == x;
}
```

```click
verifying "t.c";
int32 f(struct box* b, int32** a, int32* r) {
    views b->p;
    views b->v;
    owns a[0..2];
    ensures result == 1;
}
```

```expect
pass
```
