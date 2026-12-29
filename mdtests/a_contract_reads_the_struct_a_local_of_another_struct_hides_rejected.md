# A contract does not read a global at a local's layout

The body declares a local `s` whose struct puts `b` first. In the contract `s` is
the global, whose member `b` comes second, so the clause about its first bytes
does not follow.

```c filename=hidden_struct.c
struct pair { int a; int b; };
struct rev { int b; int a; };
struct pair s;
int f(void) {
    struct rev s;
    s.a = 1;
    return s.a;
}
```

```click
verifying "hidden_struct.c";

int32 f() {
    owns s;
    requires s.b == 7;
    ensures load<int32>(&s) == 7;
    ensures result == 1;
}
```

```expect
fail: search did not retain a complete proof
```
