# An owned resource whose pointer a call moves keeps no earlier value

`give` borrows `holder(a)`, points its field at `y`, a cell it was handed
earlier, and stores 9 there. The resource it gives back owns another cell than
the one it was lent, so `y` does not keep the 2 it held before.

```c filename=owned_holder.c
struct s { int *p; };
void hide(int *y);
void give(struct s *a, int *y);
void drop(struct s *a, int *x, int *y);
int f(void) {
    int x = 1; int y = 2;
    struct s a;
    a.p = &x;
    hide(&y);
    give(&a, &y);
    drop(&a, &x, &y);
    return y;
}
```

```click
verifying "owned_holder.c";

abstract resource stash();
resource holder(a: struct s*) { owns a->p; owns *(a->p); }

extern void hide(int32* y) {
    consumes *y;
    produces stash();
    ensures *y == old(*y);
}

extern void give(struct s* a, int32* y) {
    consumes stash();
    owns holder(a);
    ensures a->p == y;
    ensures *y == 9;
}

extern void drop(struct s* a, int32* x, int32* y) {
    consumes holder(a);
    produces *a;
    produces *x;
    produces *y;
    ensures *y == old(*y);
}

int32 f() {
    ensures result == 2;
} by {
    step_until(call(give, 0).entry);
    fold(holder(&a));
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: result == 2
```
