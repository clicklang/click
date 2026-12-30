# `old` reads a parameter that a block's local hides

Inside the block `words` is an unsigned array, and `old(words[1])` still reads
the `int` the parameter points to at the function's entry.

```c filename=old_reads_a_parameter_a_block_local_hides.c
int f(int *words) {
    int z;
    {
        unsigned int words[2];
        words[0] = 1;
        words[1] = 4000000000u;
        words[0] = 2;
    }
    z = 0;
    return z;
}
```

```click
verifying "old_reads_a_parameter_a_block_local_hides.c";

int32 f(int32* words) {
    owns words[0..2];
    requires words[1] == -1;
    ensures result == 0;
} by {
    step();
    step();
    step();
    have old(words[1]) < 5;
    have to_integer(at(function.entry, words[1])) == -1;
    have words[0] == 1;
    step_until(function.exit);
    close();
}
```

```expect
pass
```
