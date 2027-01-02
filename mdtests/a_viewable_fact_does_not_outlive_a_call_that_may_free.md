# A `viewable` fact does not outlive a call that may free

`change` owns `thing(w)`, which it may free and allocate again, and the block `q`
points into may be part of it. `views q[0..1]` would keep `q` readable.

```c filename=t.c
void change(int *w);
int f(int *p, int *q, int *w) {
    change(w);
    return p == q;
}
```

```click
verifying "t.c";

abstract resource thing(w: int32*);

extern void change(int32* w) { owns thing(w); }

int32 f(int32* p, int32* q, int32* w) {
    views p[0..1];
    requires viewable(q[0..1]);
    owns thing(w);
    ensures 0 == 0;
}
```

```expect
fail: a pointer comparison requires both pointers to be live, or one to be null
```
