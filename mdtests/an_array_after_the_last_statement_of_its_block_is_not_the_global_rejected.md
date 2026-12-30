# An array after its block's last statement does not have the global's type

A global array has the name too, so the step has one reading for each object.
`words[1]` is 4000000000 in the block's unsigned array.

```c filename=an_array_after_the_last_statement_of_its_block_is_not_the_global_rejected.c
int words[2];
int f(void) {
    int words[2];
    int z;
    {
        unsigned int words[2];
        words[0] = 1;
        words[1] = 4000000000u;
    }
    z = 0;
    return z;
}
```

```click
verifying "an_array_after_the_last_statement_of_its_block_is_not_the_global_rejected.c";

int32 f() {
    ensures result == 0;
} by {
    step();
    step();
    step();
    step();
    step();
    have words[1] < 5;
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish
```
