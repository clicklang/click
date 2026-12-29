# A member through an entry address is the member named

`old(&s)` is a pointer to the struct `s`, so `old(&s)->b` is its member `b`.

```c filename=entry_member.c
struct pair { int a; int b; };
struct pair s;
int f(void) {
    int u = 1;
    return u;
}
```

```click
verifying "entry_member.c";

int32 f() {
    owns s;
    ensures result == 1;
} by {
    step();
    step();
    have old(&s)->b == s.b by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
