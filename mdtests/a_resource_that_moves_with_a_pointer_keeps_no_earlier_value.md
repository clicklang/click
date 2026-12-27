# A resource that moves with a pointer keeps no earlier value

`give` points `p` at `y`, stores 9 there and hands the cell back as `box(*p)`.
So `stale` returns 9, and a caller that still believed the 2 `y` held before
could prove `0 == 1` from the two values.

```c filename=moved_box.c
void hide(int *y);
void give(int **p, int *y);
void back(int *y);

int stale(void) {
    int x = 1, y = 2;
    int *p = &x;
    hide(&y);
    give(&p, &y);
    back(&y);
    return y;
}
```

```click
verifying "moved_box.c";

abstract resource stash();
resource box(q: int32*) { owns *q; }

extern void hide(int32* y) {
    consumes *y;
    produces stash();
    ensures *y == old(*y);
}

extern void give(int32** p, int32* y) {
    consumes stash();
    owns *p;
    produces box(*p);
    ensures *p == y;
    ensures *y == 9;
}

extern void back(int32* y) {
    consumes box(y);
    produces *y;
    ensures *y == old(*y);
}

int32 stale() {
    ensures result == 2;
}
```

```expect
fail: result == 2
```
