# An argument may update a name the called pointer does not read

The called pointer and its argument are unsequenced, which matters only if the
argument can change what the call reads. `member` needs no contract: it checks
that the store through `p` is accepted beside the local `fp`.

```c filename=order.c
struct ops { int (*fn)(int); };
struct pair { int a; };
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
int member(struct pair *p, int (*fp)(int)) { return fp(p->a = 3); }
```

```click
verifying "order.c";
int32 f() { ensures result == 12; }
```

```expect
pass
```
