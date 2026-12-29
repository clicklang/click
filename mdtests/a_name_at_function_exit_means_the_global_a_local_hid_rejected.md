# A name at function exit means the global a local hid

The local `s` has left scope when the function has returned, so
`at(function.exit, s.b)` is the global's second member. The function returns
the value of its first.

```c filename=exit_name.c
struct pair { int a; int b; };
struct rev { int b; int a; };
struct pair s;
int f(void) {
    struct rev s;
    s.a = 1;
    return 7;
}
```

```click
verifying "exit_name.c";

int32 f() {
    owns s;
    requires s.a == 7;
    requires s.b == 9;
    ensures result == at(function.exit, s.b);
}
```

```expect
fail: `ensures result == at(function.exit, s->b)` failed
```
