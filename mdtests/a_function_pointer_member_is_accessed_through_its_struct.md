# A function-pointer member is stored and called through a struct pointer



```c filename=order.c
struct ops { int (*fn)(int); };
static int id(int a) { return a; }
int f(void) {
    struct ops o;
    struct ops *p = (struct ops *)(void *)&o;
    p->fn = id;
    return p->fn(3);
}
```

```click
verifying "order.c";
int32 f() { ensures result == 3; }
```

```expect
pass
```
