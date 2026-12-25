# A struct assignment leaves its source readable

The copy writes the target only. Reads of a source held by a view, of a
nested struct or an array member, keep their values across it. Two elements
of one array are the same object or do not overlap, whatever the indexes are.

```c filename=copy.c
struct inner { char c; int x; };
struct outer { char d; struct inner in; int a[3]; int y; };
int whole(struct outer *p, const struct outer *q) { *p = *q; return p->in.x; }
int member(struct outer *p, const struct outer *q) { p->in = q->in; return p->in.x; }
int same(struct outer *p, struct outer *q) { *p = *q; return p->y; }
int element(struct inner *w, int i, int j) { *(w + i) = *(w + j); return w[i].x; }
```

```click
verifying "copy.c";
int32 whole(struct outer* p, const struct outer* q) {
    owns *p;
    views *q;
    ensures result == q->in.x;
    ensures p->a[2] == q->a[2];
    ensures p->y == q->y;
}
int32 member(struct outer* p, const struct outer* q) {
    owns *p;
    views *q;
    ensures result == q->in.x;
    ensures p->y == old(p->y);
}
int32 same(struct outer* p, struct outer* q) {
    requires p == q;
    owns *p;
    ensures result == old(p->y);
}
int32 element(struct inner* w, int32 i, int32 j) {
    owns w[0..4];
    requires 0 <= i and i < 4;
    requires 0 <= j and j < 4;
    ensures result == old(w[j].x);
}
```

```expect
pass
```
