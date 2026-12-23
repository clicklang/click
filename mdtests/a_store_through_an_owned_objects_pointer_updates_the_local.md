# A store through an owned object's pointer updates the local

Owning `*d` separates `n` from `*d`, not from what `d->p` points to. Here that is
`n`, so `f` returns 1 and `result == 2` must fail. The control is
[a_store_to_an_owned_object_keeps_a_separately_owned_local.md](a_store_to_an_owned_object_keeps_a_separately_owned_local.md).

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
    d->p = &n;
    *d->p = 1;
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
fail: `ensures result == 2` failed
```
