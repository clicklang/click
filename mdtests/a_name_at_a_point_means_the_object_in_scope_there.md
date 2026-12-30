# A name at a point means the object in scope there

The body declares a local `s` of another struct. Before that declaration, and
once the function has returned, `s` is the global, whose member `b` comes
second. Where the local is in scope, `s` is the local, whose `b` comes first.

```c filename=point_names.c
struct pair { int a; int b; };
struct rev { int b; int a; };
struct pair s;
int f(void) {
    int u;
    u = 4;
    struct rev s;
    s.a = 1;
    s.b = 2;
    u = 5;
    return 9;
}
int g(void) {
    int u;
    u = 4;
    {
        struct rev s;
        s.a = 1;
        s.b = 2;
    }
    u = 6;
    return 9;
}
```

```click
verifying "point_names.c";

int32 f() {
    owns s;
    requires s.a == 7;
    requires s.b == 9;
    ensures result == at(function.exit, s.b);
    ensures at(function.exit, &s)->a == 7;
    ensures load<int32>(at(function.exit, &s.b)) == 9;
    ensures at(function.exit, s.a == 7);
    ensures at(statement(1).entry, s.b) == 9;
    ensures at(statement(2).entry, s.b) == 9;
    ensures at(statement(5).entry, s.b) == 2;
}

int32 g() {
    owns s;
    requires s.a == 7;
    requires s.b == 9;
    ensures result == at(function.exit, s.b);
    ensures at(statement(1).entry, s.b) == 9;
    ensures at(statement(3).entry, s.b) == 9;
} by {
    step_until(function.exit);
    have at(function.exit, &s)->b == 9 by close();
    have at(statement(3).entry, s.a) == 7 by close();
    close();
}
```

```expect
pass
```
