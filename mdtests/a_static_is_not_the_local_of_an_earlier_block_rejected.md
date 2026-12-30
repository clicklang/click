# A static is not the local of an earlier block

The static `count` hides nothing, but an earlier block had a local of that
name. In the static's block the name means the static.

```c filename=a_static_is_not_the_local_of_an_earlier_block_rejected.c
int f(void) {
    {
        int count;
        count = 5;
    }
    {
        static int count;
        int z;
        z = 1;
        z = 2;
    }
    return 0;
}
```

```click
verifying "a_static_is_not_the_local_of_an_earlier_block_rejected.c";

int32 f() {
    ensures at(statement(1).statement(2).exit, count) == 5;
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: unclosed goal
```
