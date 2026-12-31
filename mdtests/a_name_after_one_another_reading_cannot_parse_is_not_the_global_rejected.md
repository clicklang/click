# A name in a step is not the global after a name another reading cannot parse

At the `have`, `s[1]` is 6 in the global array and `t.a` is 3 in the local
struct. The first word of the global `t` is 7, but the sum is not 13.

```c filename=a_name_after_one_another_reading_cannot_parse_is_not_the_global_rejected.c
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
verifying "a_name_after_one_another_reading_cannot_parse_is_not_the_global_rejected.c";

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
    have s[1] + t.a == 13;
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish
```
