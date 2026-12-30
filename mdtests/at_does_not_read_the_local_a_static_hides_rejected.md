# `at` does not read the local a static hides

At the point the contract names, `count` is the static, which holds 8.

```c filename=at_does_not_read_the_local_a_static_hides_rejected.c
int f(void) {
    int count;
    int z;
    count = 5;
    {
        static int count;
        count = 8;
        z = count;
        z = 1;
    }
    z = count;
    return z;
}
```

```click
verifying "at_does_not_read_the_local_a_static_hides_rejected.c";

int32 f() {
    owns count;
    ensures at(statement(3).statement(2).exit, count) == 5;
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: unclosed goal
```
