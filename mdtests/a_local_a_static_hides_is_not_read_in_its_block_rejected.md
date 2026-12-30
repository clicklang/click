# A local a static hides is not read in its block

The block writes 8 to the static `count`. The local `count` still holds 5.

```c filename=a_local_a_static_hides_is_not_read_in_its_block_rejected.c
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
verifying "a_local_a_static_hides_is_not_read_in_its_block_rejected.c";

int32 f() {
    owns count;
    ensures result == 5;
} by {
    step();
    step();
    step();
    step();
    step();
    have count == 5;
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish
```
