# A contract does not read the global a static hides

At the point the contract names, `count` is the static of the block.

```c filename=a_contract_does_not_read_the_global_a_static_hides_rejected.c
int count;

int f(void) {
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
verifying "a_contract_does_not_read_the_global_a_static_hides_rejected.c";

int32 f() {
    views count;
    requires count == 9;
    ensures at(statement(0).statement(2).exit, count) == 9;
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: unclosed goal
```
