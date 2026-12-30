# A name in a proof step where a local is visible is not the global

The global `s` holds 9 in `b`, and the local that hides it holds 2.

```c filename=a_name_in_a_step_beside_its_local_is_not.c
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
verifying "a_name_in_a_step_beside_its_local_is_not.c";

int32 f() {
    owns s;
    requires s.a == 7;
    requires s.b == 9;
    ensures s.b == 9;
} by {
    step();
    step();
    step();
    have s.b == 9;
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish
```
