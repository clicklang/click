# A name at a point before a local hides it

`statement(1)` runs before the local `s` is declared, so `s.b` there is the
global's second member, not its first.

```c filename=earlier_name.c
struct pair { int a; int b; };
struct rev { int b; int a; };
struct pair s;
int f(void) {
    int u;
    u = 4;
    struct rev s;
    s.a = 1;
    return u;
}
```

```click
verifying "earlier_name.c";

int32 f() {
    owns s;
    requires s.a == 7;
    requires s.b == 9;
    ensures at(statement(1).entry, s.b) == 7;
}
```

```expect
fail: `ensures at(statement(1).entry, s->b) == 7` failed
```
