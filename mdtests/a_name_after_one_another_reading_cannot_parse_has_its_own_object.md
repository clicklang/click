# A name in a step is read as its local after a name that is still the global

At the `have`, `s` is the global array and `t` is the local struct. Read as the
local array of structs, `s[1] + ...` does not parse, so that reading ends before
`t`.

```c filename=a_name_after_one_another_reading_cannot_parse_has_its_own_object.c
struct pair { int a; int b; };
struct rev { int b; int a; };
int s[2];
int t[2];
int f(void) {
    struct rev t;
    t.a = 3;
    t.b = 4;
    struct pair s[2];
    s[0].a = 1;
    s[1].b = 2;
    return 0;
}
```

```click
verifying "a_name_after_one_another_reading_cannot_parse_has_its_own_object.c";

int32 f() {
    owns s[0..2];
    owns t[0..2];
    requires s[1] == 6;
    requires t[0] == 7;
    ensures result == 0;
} by {
    step();
    step();
    step();
    have s[1] + t.a == 9;
    step_until(function.exit);
    close();
}
```

```expect
pass
```
