# A member through an entry address is not the first member

`old(&s)->b` used to read the struct's first bytes, which are the member `a`.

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
    have old(&s)->b == s.a by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `old(&s)->b == s->a`
```
