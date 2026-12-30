# A global a static hides is not read in its scope

Nothing is known of the static `count`, only of the global of that name.

```c filename=a_global_a_static_hides_is_not_read_in_its_scope_rejected.c
int count;

int f(void) {
    static int count;
    int z;
    z = 0;
    return z;
}
```

```click
verifying "a_global_a_static_hides_is_not_read_in_its_scope_rejected.c";

int32 f() {
    views count;
    requires count == 9;
    ensures result == 0;
} by {
    step();
    step();
    have count == 9;
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish
```
