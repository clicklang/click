# A name inside the statement that hides it is refused

The call belongs to the statement that declares the local `s`, so its exit does
not tell whether `s` is the local or the global of another struct.
`statement(2).entry` and `statement(2).exit` do.

```c filename=hiding_statement.c
struct pair { int a; int b; };
struct rev { int b; int a; };
struct pair s;
struct rev make(void) {
    struct rev r;
    r.a = 1;
    r.b = 2;
    return r;
}
int f(void) {
    int u;
    u = 4;
    struct rev s = make();
    return s.a;
}
```

```click
verifying "hiding_statement.c";

struct rev make() {
    ensures result.a == 1;
    ensures result.b == 2;
}

int32 f() {
    owns s;
    requires s.b == 9;
    ensures at(statement(2).call(make, 0).exit, s.b) == 9;
}
```

```expect
fail: `s` names more than one object in this function
```
