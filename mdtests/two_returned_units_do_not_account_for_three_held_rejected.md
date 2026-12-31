# two returned units do not account for three held

The two returned boxes are enough for the `2 of box(0)` that `get2` hands over,
and either is enough for the one `get` does. They are not enough for both.

```c filename=two_returned_units_do_not_account_for_three_held_rejected.c
void get(void);
void get2(void);

void f(void) {
    get2();
    get();
}
```

```click
verifying "two_returned_units_do_not_account_for_three_held_rejected.c";

resource blk(p: int32*) {
    owns allocation(p, 4);
    owns *p;
}

resource box(k: int32) {
    let q: int32* where 0 == 0;
    owns blk(q);
}

extern void get() {
    produces box(0);
}

extern void get2() {
    produces 2 of box(0);
}

void f() {
    produces box(0);
    produces box(0);
}
```

```expect
fail: live allocation obligation was neither returned nor freed
```
