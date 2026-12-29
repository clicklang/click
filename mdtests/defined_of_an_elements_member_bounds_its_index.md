# `defined(&n->m[i].b)` states the range of the index

The array member's own bytes are known, so the claim keeps the selected member
of element `i` inside them. A call shows the same range.

```c filename=run.c
struct i2 { int a; int b; };
struct outer { int x; struct i2 m[2]; int t[3]; };
struct outer go;
int f(struct outer *n, int i) { return 0; }
int g(int i) { int *y = &go.m[i].b; return 0; }
int top(void) { return g(1); }
```

```click
verifying "run.c";

int32 f(struct outer* n, int32 i) {
    requires defined(&n->m[i].b);
    ensures 0 <= i and i <= 1;
}

int32 g(int32 i) { requires defined(&go.m[i].b); ensures result == 0; }

int32 top() { ensures result == 0; }
```

```expect
pass
```
