# A resource over its own pointer has the value the call gives

`holder(a)` owns the field `a->p` and the cell it points to. `give` points the
field at `y` and stores 9 there, and the caller reads that 9.

```c filename=holder.c
struct s { int *p; };
void take(struct s *a);
void hide(int *y);
void give(struct s *a, int *y);

int f(void) {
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

int32 f() {
    ensures result == 9;
} by {
    step_until(call(give, 0).entry);
    step();
    unfold(holder(&a));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
