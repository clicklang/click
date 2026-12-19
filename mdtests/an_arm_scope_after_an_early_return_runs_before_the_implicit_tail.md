# An arm's scope after an early return runs before the implicit tail

The first branch has one survivor. The second branch finishes the remaining
execution privately, opening the cell for the store before the return.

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
    branch {
        true => { step(); close(); }
        false => {}
    }
    branch {
        true => { step(); close(); }
        false => {
            finish();
            with(cell(p)) {
                step();
            }
            step();
            close();
        }
    }
}
```

```expect
pass
```
