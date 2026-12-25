# A member of an indexed element is defined for some index

`&n->m[i].b` is defined where `i` is 0 or 1, so the requirement is no
contradiction.

```c filename=run.c
struct i2 { int a; int b; };
struct outer { int x; struct i2 m[2]; int t[3]; };
int f(struct outer *n, int i) { return 0; }
```

```click
verifying "run.c";

int32 f(struct outer* n, int32 i) {
    requires defined(&n->m[i].b);
    ensures 0 == 1;
}
```

```expect
fail: ensures 0 == 1
```
