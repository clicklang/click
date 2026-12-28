# A resource that moves with a pointer has the value the call gives

`give` points `p` at `y`, stores 9 there and hands the cell back as `box(*p)`.
The caller learns the 9 and keeps the 5 in `z`, which it held all along.

```c filename=moved_box.c
void hide(int *y);
void give(int **p, int *y);
void back(int *y);

int moved(void) {
    int x = 1, y = 2, z = 5;
    int *p = &x;
    hide(&y);
    give(&p, &y);
    back(&y);
    return y + z;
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

int32 moved() {
    ensures result == 14;
}
```

```expect
pass
```
