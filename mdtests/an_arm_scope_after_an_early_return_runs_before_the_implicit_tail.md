# An arm's scope after an early return runs before the implicit tail

`put` returns early twice and then stores through a resource it opens with
`with`. The whole-claim expansion of its `branch` proof writes each early
return as a proof `if`: the first arm returns, and the second arm continues
to the exit, with the `with` scope inside it. The proof is followed by the
implicit tail.

The checked driver used to run only the second arm's leading steps there.
When the arm's rest was a scope, not plain steps, it declined. No driver
accepted the script, so the expansion audit refused this proof with "no
checked proof driver accepts this proof script's shape". The arm's rest now
runs to its own end before the implicit tail, so the expanded proof verifies
as the original does.

```c filename=an_arm_scope_after_an_early_return_runs_before_the_implicit_tail.c
int32 put(int32* p, int32 x, int32 y) {
    if (x == 0) {
        return -1;
    }
    if (y == 0) {
        return -1;
    }
    p[0] = 1;
    return 1;
}
```

```click
resource cell(p: int32*) { owns p[0..1]; }
verifying "an_arm_scope_after_an_early_return_runs_before_the_implicit_tail.c";
int32 put(int32* p, int32 x, int32 y) {
    owns cell(p);
    ensures result == -1 or result == 1;
} by {
    if at(region(0).entry, x) == at(region(0).entry, 0) {
        step();
        step();
        close();
    } else {
        step();
        step();
    }
    if at(region(3).entry, y) == at(region(3).entry, 0) {
        step();
        step();
        close();
    } else {
        step();
        step();
        with(cell(p)) {
            step();
        }
        step();
        close();
    }
}
```

```expect
pass
```
