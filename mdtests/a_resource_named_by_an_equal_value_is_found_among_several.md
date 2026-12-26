# A resource named by an equal value is found among several

`f` holds two `slot` resources. The call needs the one for `w`, which is held as
the one for `u`, and `w == u`.

```c filename=slots.c
void use(int u);
void swap(int u, int v);
void f(int u, int v, int w) { use(w); }
void g(int u, int v, int x, int y) { swap(x, y); }
```

```click
verifying "slots.c";
abstract resource slot(u: int32);
extern void use(int32 u) { owns slot(u); }
extern void swap(int32 u, int32 v) { consumes slot(u); consumes slot(v); }

void f(int32 u, int32 v, int32 w) {
    owns slot(u);
    owns slot(v);
    requires w == u;
}

void g(int32 u, int32 v, int32 x, int32 y) {
    consumes slot(u);
    consumes slot(v);
    requires x == v;
    requires y == u;
}
```

```expect
pass
```
