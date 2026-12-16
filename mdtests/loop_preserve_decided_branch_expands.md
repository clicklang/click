# A decided C branch in a loop body expands to a checked execution split

The loop body's C `if` tests `a[i] == 0`, which the precondition refutes, so
the kernel decides the branch: only the `else` arm is feasible. The proof
spells that with `branch { true => { close(); } false => { step(); } }`.
Whole-claim expansion keeps the checked C split as a `branch` and leaves
the refuted arm empty. The continuation must run only on the feasible
path. The regression test in `src/surface/tests/expansion_tests.rs` checks
that shape and replays the expansion with implicit solving disabled.

```c filename=loop_preserve_decided_branch_expands.c
int32 count_zero_run(int32* a, int32 n) {
    int32 i;
    int32 c;
    i = 0;
    c = 0;
    while (i < n) {
        if (a[i] == 0) {
            c = c + 1;
        } else {
            c = 0;
        }
        i = i + 1;
    }
    return c;
}
```

```click
verifying "loop_preserve_decided_branch_expands.c";

int32 count_zero_run(int32* a, int32 n) {
    views a[0..n];
    requires 0 <= n;
    requires forall (k: int32) { 0 <= k and k < n implies a[k] == 1 };
    ensures result == 0;
} by {
    step();
    step();
    step();
    step();
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        invariant c == 0;
        initialize by close();
        maintain by {
            let iteration = statement(4).statement(0).entry;
            have a[i] == 1 by {
                instantiate(forall (k: int32) { 0 <= k and k < n implies a[k] == 1 }, i);
                close();
            }
            have to_integer(i + 1) <= to_integer(n);
            branch {
                true => { close(); }
                false => {
                    step();
                }
            }
            step();
            have 0 <= i and i <= n;
            have c == 0;
            have 0 <= to_integer(0 - at(iteration, i) + n - 1) by {
                deduce(
                    0 <= at(iteration, i),
                    at(iteration, i) < n,
                    0 <= n
                );
            }
            have to_integer(0 - at(iteration, i) + n - 1) < to_integer(0 - at(iteration, i) + n) by {
                deduce(
                    0 <= at(iteration, i),
                    at(iteration, i) < n,
                    0 <= n
                );
            }
        }
    }
    step();
    close();
}
```

```expect
pass
```
