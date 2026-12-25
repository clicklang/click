# A store to an owned object keeps a separately owned local

`f` owns both `n` and the object `make` returned, so the two share no byte: the
store to `d->v` leaves the 2 that `set_two` put in `n`.

```c filename=p.c
struct box {
    int *p;
    int v;
};

void set_two(int *a);
struct box *make(void);

int f(void) {
    int n = 0;
    set_two(&n);
    struct box *d = make();
    d->v = 1;
    int x = n;
    return x;
}
```

```click
verifying "p.c";

extern void set_two(int32 *a) {
    owns *a;
    ensures *a == 2;
}

extern struct box *make() {
    produces *result;
    ensures aligned(result, 8);
}

int32 f() {
    ensures result == 2;
}
```

```expect
pass
```
