# A contract reads the struct a local of another struct hides

The body declares a local `s` of another struct. The contract's `s` is still the
global, whose member `a` comes first.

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
    requires s.a == 7;
    ensures load<int32>(&s) == 7;
    ensures result == 1;
}
```

```expect
pass
```
