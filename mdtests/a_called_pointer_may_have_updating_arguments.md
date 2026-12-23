# An argument may update a name the called pointer does not read



```c filename=order.c
struct ops { int (*fn)(int); };
static int id(int a) { return a; }
int f(void) {
    struct ops o;
    struct ops *p = &o;
    int (*fp)(int) = id;
    int i = 3;
    o.fn = id;
    int r = p->fn(i++);
    int s = fp(i++);
    return r + s + i;
}
```

```click
verifying "order.c";
int32 f() { ensures result == 12; }
```

```expect
pass
```
