# a post-execution condition cannot name a returned local

After `return`, the function's body locals have left scope: a proof `if`
written after the last `step()` names only the parameters and `result`, so
the bare `&loc[0] == &loc[u]` has no value for `loc`. The split is refused at
the `if`, naming the local and where it left scope. It used to be dropped as
a driver decline, which surfaced as the internal error "no checked proof
driver accepts this proof script's shape". Written as
`at(region(4).entry, &loc[0]) == at(region(4).entry, &loc[u])`, the same
comparison reads `loc` while it is still live and verifies.

```c filename=a_post_execution_condition_cannot_name_a_returned_local.c
int32 may_hit_either(int32 u) {
    int32 loc[2];
    loc[0] = 5;
    loc[1] = 5;
    loc[u] = 7;
    return loc[0];
}
```

```click
verifying "a_post_execution_condition_cannot_name_a_returned_local.c";

int32 may_hit_either(int32 u) {
    requires 0 <= u;
    requires u < 2;
    ensures result >= 5;
} by {
    step(); step(); step(); step(); step();
    if &loc[0] == &loc[u] { finish(); close(); } else { finish(); close(); }
}
```

```expect
fail: `loc` is a local of `may_hit_either`, and it left scope when `may_hit_either` returned, at `function.exit`
```
