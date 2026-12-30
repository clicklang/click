# `old` does not give a global array the type of the local that hides it

Inside the block `words` is an unsigned array, and `old(words[1])` still reads
the global `int` array at the function's entry.
That is -1, not the 4294967295 an unsigned reading gives.

```c filename=old_does_not_give_a_global_array_the_type_of_the_local_that_hides_it_rejected.c
int words[2];

int f(void) {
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
verifying "old_does_not_give_a_global_array_the_type_of_the_local_that_hides_it_rejected.c";

int32 f() {
    owns words[0..2];
    requires words[1] == -1;
    ensures result == 0;
} by {
    step();
    step();
    step();
    have to_integer(old(words[1])) == 4294967295;
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish
```
