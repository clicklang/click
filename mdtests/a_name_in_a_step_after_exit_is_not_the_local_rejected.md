# A name in a proof step after the exit is not the local

The local `s` holds 2 in `b` until it leaves scope at the exit.

```c filename=a_name_in_a_step_after_exit_is_not_the_l.c
struct pair { int a; int b; };
struct rev { int b; int a; };
struct pair s;
int f(void) {
    struct rev s;
    s.a = 1;
    s.b = 2;
    return 1;
}
```

```click
verifying "a_name_in_a_step_after_exit_is_not_the_l.c";

int32 f() {
    owns s;
    requires s.a == 7;
    requires s.b == 9;
    ensures s.b == 9;
} by {
    step_until(function.exit);
    have s.b == 2;
    close();
}
```

```expect
fail: could not establish
```
