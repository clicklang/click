# `at` reads an array at the type it has at the point

The recorded state at a point has its own `words`: the block's unsigned array at
the end of the block, and the `int` array outside it.

```c filename=at_reads_an_array_at_the_type_it_has_at_the_point.c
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
verifying "at_reads_an_array_at_the_type_it_has_at_the_point.c";

int32 f() {
    ensures result == 0;
} by {
    step_until(statement(4).entry);
    step();
    step();
    step();
    have at(statement(4).entry, words[1]) < 5;
    have words[1] > 5;
    step();
    have at(statement(4).statement(2).exit, words[1]) > 5;
    have words[1] < 5;
    step_until(function.exit);
    close();
}
```

```expect
pass
```
