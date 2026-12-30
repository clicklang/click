# An array keeps its element type after its block's last statement

The block has run its last statement, and the statement after it is outside. The
name still means the block's unsigned array there, not the `int` array it hides.

```c filename=an_array_after_the_last_statement_of_its_block_keeps_its_element_type.c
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
verifying "an_array_after_the_last_statement_of_its_block_keeps_its_element_type.c";

int32 f() {
    ensures result == 0;
} by {
    step();
    step();
    step();
    step();
    step();
    have words[1] > 5;
    step_until(function.exit);
    close();
}
```

```expect
pass
```
