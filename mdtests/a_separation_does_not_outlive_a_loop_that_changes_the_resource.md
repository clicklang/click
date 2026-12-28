# A separation does not outlive a loop that changes the resource

The loop declares `vec(n, d)` and lengthens it, so after the loop `slot` may be
`&d[1]`.

```c filename=a_separation_does_not_outlive_a_loop_that_changes_the_resource.c
int f(int *n, int *d, int *slot) {
    int i = 0;
    while (i < 1) {
        *n = 2;
        i = i + 1;
    }
    return 1;
}
```

```click
import click::separation;
verifying "a_separation_does_not_outlive_a_loop_that_changes_the_resource.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
int32 f(int32* n, int32* d, int32* slot) {
    owns vec(n, d);
    consumes d[1..2];
    requires *n == 1;
    requires separate(vec(n, d), memory(*slot));
} by {
    step_until(statement(1).entry);
    loop {
        invariant 0 <= i;
        invariant i <= 1;
        decreases 1 - i;
        owns vec(n, d);
        owns d[1..2];
    }
    have separate(vec(n, d), memory(*slot)) by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `separate(vec(n, d), memory(slot[0..1]))`
```
