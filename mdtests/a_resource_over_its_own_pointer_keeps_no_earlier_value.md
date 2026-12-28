# A resource over its own pointer keeps no earlier value

`holder(a)` owns the field `a->p` and the cell it points to, so where its
memory lies is read from memory the call hands back. `give` points the field at
`y` and stores 9 there; `y` does not keep the 2 it held before.

```c filename=holder.c
struct s { int *p; };
void take(struct s *a);
void hide(int *y);
void give(struct s *a, int *y);

int stale(void) {
    int x = 1;
    int y = 2;
    struct s a;
    a.p = &x;
    take(&a);
    hide(&y);
    give(&a, &y);
    return y;
}
```

```click
verifying "holder.c";

abstract resource field();
abstract resource stash();
resource holder(a: struct s*) { owns a->p; owns *(a->p); }

extern void take(struct s* a) {
    consumes a->p;
    produces field();
    ensures a->p == old(a->p);
}

extern void hide(int32* y) {
    consumes *y;
    produces stash();
    ensures *y == old(*y);
}

extern void give(struct s* a, int32* y) {
    consumes field();
    consumes stash();
    produces holder(a);
    ensures a->p == y;
    ensures *y == 9;
}

int32 stale() {
    ensures result == 2;
} by {
    step_until(call(give, 0).entry);
    step();
    unfold(holder(&a));
    step_until(function.exit);
    close();
}
```

```expect
fail: result == 2
```
