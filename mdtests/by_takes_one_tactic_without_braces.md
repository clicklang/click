# by takes one tactic without braces

A one-step proof needs no block: `by T(args);` is `by { T(args); }` for any
tactic written as a call, on a claim and on a `have`, including `deduce` with an explicit list of premises.

```click
theorem one_step_proofs(x: int32) {
    requires 0 <= x;
    ensures 0 <= x by close();
    ensures x + 0 == x + 0 by close();
    ensures 0 <= x by {
        have x == x by close();
        have 0 <= x by deduce(0 <= x);
        close();
    }
}
```

```expect
pass
```
