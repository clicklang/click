# A local every switch case frees is not usable after the switch

The cases meet after their `break`s, where neither case's fact about `d` is kept.

```c filename=t.c
int *get(void);
void drop_at(int **x);
int f(int k) {
    int *d;
    int u;
    d = get();
    switch (k) {
    case 1:
        drop_at(&d);
        break;
    default:
        drop_at(&d);
        break;
    }
    u = d == 0;
    return u;
}
```

```click
verifying "t.c";

extern int32* get() {
    ensures result != 0;
    produces result[0..1];
    produces allocation(result, 4);
}
extern void drop_at(int32** x) {
    owns *x;
    requires *x != 0;
    consumes (*x)[0..1];
    consumes allocation(*x, 4);
    ensures *x == old(*x);
}

int32 f(int32 k) {
    ensures true;
} by {
    step();
    step();
    step();
    step();
    branch {
        1 => { step(); step(); }
        default => { step(); step(); }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
