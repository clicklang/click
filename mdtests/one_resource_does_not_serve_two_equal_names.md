# One resource does not serve two equal names

`x` and `y` are both `u`, so `swap` needs two of `slot(u)`, and `g` holds one.

```c filename=slots.c
void swap(int u, int v);
void g(int u, int v, int x, int y) { swap(x, y); }
```

```click
verifying "slots.c";
abstract resource slot(u: int32);
extern void swap(int32 u, int32 v) { consumes slot(u); consumes slot(v); }

void g(int32 u, int32 v, int32 x, int32 y) {
    consumes slot(u);
    consumes slot(v);
    requires x == u;
    requires y == u;
}
```

```expect
fail: missing resource fact `owns slot(y)
```
