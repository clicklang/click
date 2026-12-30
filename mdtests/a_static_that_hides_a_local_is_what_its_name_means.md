# A static that hides a local is what its name means

Inside the block `count` is the static, at each step, in `at(...)` and in the
contract. After the block it is the local again.

```c filename=a_static_that_hides_a_local_is_what_its_name_means.c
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
verifying "a_static_that_hides_a_local_is_what_its_name_means.c";

int32 f() {
    owns count;
    ensures result == 5;
    ensures at(statement(3).statement(2).exit, count) == 8;
} by {
    step();
    step();
    step();
    have count == 5;
    step();
    step();
    have count == 8;
    step();
    have count == 8;
    step();
    step();
    have count == 5;
    have at(statement(3).statement(2).exit, count) == 8;
    step_until(function.exit);
    close();
}
```

```expect
pass
```
