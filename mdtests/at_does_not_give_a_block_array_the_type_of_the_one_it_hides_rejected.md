# `at` does not give a block's array the type of the one it hides

The recorded state at a point has its own `words`: the block's unsigned array at
the end of the block, and the `int` array outside it.
The block's `words[1]` is 4000000000.

```c filename=at_does_not_give_a_block_array_the_type_of_the_one_it_hides_rejected.c
int f(void) {
    int z;
    int words[2];
    words[0] = 7;
    words[1] = -1;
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
verifying "at_does_not_give_a_block_array_the_type_of_the_one_it_hides_rejected.c";

int32 f() {
    ensures result == 0;
} by {
    step_until(statement(4).entry);
    step();
    step();
    step();
    step();
    have at(statement(4).statement(2).exit, words[1]) < 5;
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish
```
