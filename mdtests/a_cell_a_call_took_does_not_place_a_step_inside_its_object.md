# a cell a call took does not place a step inside its object

`o->v[2].k` was held before `drop`, not after it. The step is checked against
what the function holds at the step, so nothing shows that `o->v + 1` is still
inside a live object.

```c filename=t.c
struct in { int a[3]; int k; };
struct out { struct in v[4]; int t; };
void drop(struct out *o);
int f(struct out *o) { drop(o); struct in *q = o->v + 1; return 0; }
```

```click
verifying "t.c";

extern void drop(struct out* o) {
    consumes o->v[2].k;
}

int32 f(struct out* o) {
    consumes o->v[2].k;
    ensures result == 0;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
