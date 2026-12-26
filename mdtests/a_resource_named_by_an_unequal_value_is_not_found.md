# A resource named by an unequal value is not found

`f` holds `slot(u)` and `slot(v)`, and nothing says `w` is either.

```c filename=slots.c
void use(int u);
void f(int u, int v, int w) { use(w); }
```

```click
verifying "slots.c";
abstract resource slot(u: int32);
extern void use(int32 u) { owns slot(u); }

void f(int32 u, int32 v, int32 w) {
    owns slot(u);
    owns slot(v);
    requires w == u + 1;
}
```

```expect
fail: missing resource fact `owns slot(w)`
```
