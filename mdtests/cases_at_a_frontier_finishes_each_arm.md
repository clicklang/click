# `cases` at an execution frontier finishes each arm

At an execution frontier `cases` splits on an available disjunction: each arm receives exactly its own disjunct, here `x == 1`, `x == 2` or `x == 3`. Each arm states `x > 0` from its equality, then runs the rest of the function
and finishes its own path. Nothing after the `cases` drives that execution.

```c filename=cases_at_a_frontier_finishes_each_arm.c
int32 f(int32 x) {
    if (x > 0) {
        return 1;
    }
    return 0;
}
```

```click
verifying "cases_at_a_frontier_finishes_each_arm.c";

int32 f(int32 x) {
    requires x == 1 or x == 2 or x == 3;
    ensures result == 1;
} by {
    cases {
        x == 1 => { have x > 0; }
        x == 2 => { have x > 0; }
        x == 3 => { have x > 0; }
    }
}
```

```expect
pass
```
