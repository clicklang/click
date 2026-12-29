# A member of an indexed element is not undefined for every index

Nothing refutes `&n->m[i].b`: `i` may be 0.

```c filename=run.c
struct i2 { int a; int b; };
struct outer { int x; struct i2 m[2]; int t[3]; };
int f(struct outer *n, int i) { return 0; }
```

```click
verifying "run.c";

int32 f(struct outer* n, int32 i) {
    ensures not defined(&n->m[i].b);
}
```

```expect
fail: ensures not defined(&(n->m[i]->b))
```
