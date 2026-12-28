# `defined(&n->rb[i].right)` claims every selection of the place

C forms the place `n->rb[i].right` at once, so its address claims that `rb` lies in
the object `n` designates and that element `i` lies in `rb`. The requirement lets
`g` form the address, and `f` shows it from the object it holds.

```c filename=run.c
struct link { int left; int right; };
struct outer { int z; struct link rb[3]; int size; };
int g(struct outer *n, int i) { int *t = &n->rb[i].right; return 0; }
int f(struct outer *n) { return g(n, 2); }
```

```click
verifying "run.c";

int32 g(struct outer* n, int32 i) {
    requires 0 <= i and i < 3;
    requires defined(&n->rb[i].right);
    ensures result == 0;
}

int32 f(struct outer* n) { views n[0..1]; ensures result == 0; }
```

```expect
pass
```
