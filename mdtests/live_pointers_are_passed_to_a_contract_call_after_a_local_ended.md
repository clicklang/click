# Live and null pointers are passed by contract after another local ended

A variable or field that held the dead pointer may be passed once it is
overwritten, and an executed body may take the dead pointer and not use it.

```c filename=live_contract_arguments.c
struct holder { int *p; };

static int *g(void) {
    int v = 3;
    return &v;
}

static int second(int *p, int n) { return n; }

int nonnull(int *p) { return p != 0; }
int filled(struct holder h) { return h.p != 0; }

int live(void) {
    int x = 1;
    int *p = g();
    p = &x;
    return nonnull(p);
}

int null(void) {
    int *p = g();
    p = 0;
    return nonnull(p);
}

int field(void) {
    int x = 1;
    struct holder h;
    int *p = g();
    h.p = p;
    h.p = &x;
    return filled(h);
}

int ignored(void) { return second(g(), 4); }
```

```click
verifying "live_contract_arguments.c";

int nonnull(int *p) {
    ensures p != 0 implies result == 1;
    ensures p == 0 implies result == 0;
}
int filled(struct holder h) {
    ensures h.p != 0 implies result == 1;
    ensures h.p == 0 implies result == 0;
}

int live() { ensures result == 1; }
int null() { ensures result == 0; }
int field() { ensures result == 1; }
int ignored() { ensures result == 4; }
```

```expect
pass
```
