# An inlined write after a contracted one changes the local

Both calls write `x` through `d->p`, and the second gives it 5.

```c filename=order.c
struct box { int *p; int v; };
struct box *make(int *p);
void put(int *a, int v);
static void set(int *a, int v) { put(a, v); }
int f(void) {
    int x = 2;
    struct box *d = make(&x);
    put(d->p, 7);
    set(d->p, 5);
    return x;
}
```

```click
verifying "order.c";
extern struct box *make(int *p) {
    produces *result;
    ensures aligned(result, 8);
    ensures result->p == p;
}

extern void put(int *a, int32 v) {
    owns *a;
    ensures *a == v;
}

int f() {
    ensures result == 5;
}
```

```expect
pass
```
