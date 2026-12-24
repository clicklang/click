# A pointer to an ended local may be copied, passed, returned and replaced

Moving the pointer does not use its value. Pointers to live locals compare as
before, also after another local has ended.

```c filename=ended_local_moved.c
struct holder { int *p; int n; };

static int *same(int *p) { return p; }

int moved(void) {
    struct holder h;
    int *p;
    { int v = 3; p = &v; }
    h.p = p;
    h.n = 4;
    struct holder copy = h;
    int *q = same(p);
    q = 0;
    if (q) return 0;
    return copy.n;
}

int live(void) {
    int x = 1;
    int y = 2;
    int *p;
    { int v = 3; p = &v; }
    p = &x;
    if (!p) return 0;
    return p != &y;
}
```

```click
verifying "ended_local_moved.c";

int moved() { ensures result == 4; }
int live() { ensures result == 1; }
```

```expect
pass
```
